// La matrice QR est dessinée dans un canvas : aucune image ni bibliothèque QR externe.
const QR_VERSION = 5;
const QR_SIZE = QR_VERSION * 4 + 17;
const QR_DATA_CODEWORDS = 108;
const QR_ECC_CODEWORDS = 26;
const QR_QUIET_ZONE = 4;
const QR_SCALE = 4;

const games = {
  chess: {
    name: 'Échecs express',
    description: 'Scanne le code pour défier quelqu’un aux échecs.',
    capacity: 2
  },
  race: {
    name: 'Pixel sprint',
    description: 'Scanne le code pour rejoindre une course entre amis.',
    capacity: 4
  }
};

const state = {
  game: 'chess',
  roomCode: makeRoomCode(),
  roomNumber: 1,
  players: 1
};

const qrCanvas = document.querySelector('#qr-code');
const qrContext = qrCanvas.getContext('2d');
const gameDescription = document.querySelector('#game-description');
const roomCode = document.querySelector('#room-code');
const playerCount = document.querySelector('#player-count');
const playerCapacity = document.querySelector('#player-capacity');
const roomNumber = document.querySelector('#room-number');
const toast = document.querySelector('#join-toast');
let toastTimer;

// Version 5-L en mode octet, assez grande pour une URL de salle de jeu.
function makeQrMatrix(text) {
  const bytes = new TextEncoder().encode(text);
  if (bytes.length > 106) {
    throw new Error('Le lien de la salle dépasse la capacité du code QR.');
  }

  const bits = [];
  const appendBits = (value, length) => {
    for (let bit = length - 1; bit >= 0; bit -= 1) bits.push((value >>> bit) & 1);
  };
  appendBits(0b0100, 4);
  appendBits(bytes.length, 8);
  bytes.forEach((byte) => appendBits(byte, 8));
  for (let i = 0; i < Math.min(4, QR_DATA_CODEWORDS * 8 - bits.length); i += 1) bits.push(0);
  while (bits.length % 8) bits.push(0);

  const data = [];
  for (let i = 0; i < bits.length; i += 8) {
    data.push(bits.slice(i, i + 8).reduce((value, bit) => (value << 1) | bit, 0));
  }
  for (let pad = 0; data.length < QR_DATA_CODEWORDS; pad += 1) {
    data.push(pad % 2 === 0 ? 0xec : 0x11);
  }

  const multiply = (left, right) => {
    let product = 0;
    for (let i = 7; i >= 0; i -= 1) {
      product = (product << 1) ^ ((product >>> 7) * 0x11d);
      product ^= ((right >>> i) & 1) * left;
    }
    return product;
  };
  let generator = [1];
  let root = 1;
  for (let i = 0; i < QR_ECC_CODEWORDS; i += 1) {
    const next = new Array(generator.length + 1).fill(0);
    generator.forEach((coefficient, index) => {
      next[index] ^= coefficient;
      next[index + 1] ^= multiply(coefficient, root);
    });
    generator = next;
    root = multiply(root, 2);
  }
  const remainder = new Array(QR_ECC_CODEWORDS).fill(0);
  data.forEach((byte) => {
    const factor = byte ^ remainder.shift();
    remainder.push(0);
    remainder.forEach((value, index) => {
      remainder[index] = value ^ multiply(generator[index + 1], factor);
    });
  });
  const codewords = data.concat(remainder);

  const matrix = Array.from({ length: QR_SIZE }, () => new Array(QR_SIZE).fill(null));
  const set = (x, y, value) => {
    if (x >= 0 && x < QR_SIZE && y >= 0 && y < QR_SIZE) matrix[y][x] = value;
  };
  const finder = (left, top) => {
    for (let dy = -1; dy <= 7; dy += 1) {
      for (let dx = -1; dx <= 7; dx += 1) {
        const x = left + dx;
        const y = top + dy;
        const inFinder = dx >= 0 && dx <= 6 && dy >= 0 && dy <= 6;
        const dark = inFinder && (
          dx === 0 || dx === 6 || dy === 0 || dy === 6 ||
          (dx >= 2 && dx <= 4 && dy >= 2 && dy <= 4)
        );
        set(x, y, dark);
      }
    }
  };

  finder(0, 0);
  finder(QR_SIZE - 7, 0);
  finder(0, QR_SIZE - 7);
  for (let dy = -2; dy <= 2; dy += 1) {
    for (let dx = -2; dx <= 2; dx += 1) {
      set(30 + dx, 30 + dy, Math.max(Math.abs(dx), Math.abs(dy)) !== 1);
    }
  }
  for (let i = 8; i < QR_SIZE - 8; i += 1) {
    if (matrix[6][i] === null) set(i, 6, i % 2 === 0);
    if (matrix[i][6] === null) set(6, i, i % 2 === 0);
  }

  // Réserve les emplacements du format avant d'insérer les données.
  for (let i = 0; i < 15; i += 1) {
    if (i < 6) set(8, i, false);
    else if (i < 8) set(8, i + 1, false);
    else if (i === 8) set(7, 8, false);
    else set(14 - i, 8, false);
    if (i < 8) set(QR_SIZE - 1 - i, 8, false);
    else set(8, QR_SIZE - 15 + i, false);
  }
  set(8, QR_SIZE - 8, true);

  const mask = (x, y) => ((x + y) % 2) === 0;
  let bitIndex = 0;
  let upward = true;
  for (let right = QR_SIZE - 1; right >= 1; right -= 2) {
    if (right === 6) right -= 1;
    for (let step = 0; step < QR_SIZE; step += 1) {
      const y = upward ? QR_SIZE - 1 - step : step;
      for (let offset = 0; offset < 2; offset += 1) {
        const x = right - offset;
        if (matrix[y][x] !== null) continue;
        const bit = bitIndex < codewords.length * 8
          ? (codewords[bitIndex >>> 3] >>> (7 - (bitIndex & 7))) & 1
          : 0;
        set(x, y, Boolean(bit) !== mask(x, y));
        bitIndex += 1;
      }
    }
    upward = !upward;
  }

  // Les bits de format indiquent un niveau de correction L et le masque choisi.
  const formatData = 0b01000;
  let formatRemainder = formatData;
  for (let i = 0; i < 10; i += 1) {
    formatRemainder = (formatRemainder << 1) ^ ((formatRemainder >>> 9) * 0x537);
  }
  const formatBits = ((formatData << 10) | formatRemainder) ^ 0x5412;
  for (let i = 0; i < 15; i += 1) {
    const dark = ((formatBits >>> i) & 1) !== 0;
    if (i < 6) set(8, i, dark);
    else if (i < 8) set(8, i + 1, dark);
    else if (i === 8) set(7, 8, dark);
    else set(14 - i, 8, dark);
    if (i < 8) set(QR_SIZE - 1 - i, 8, dark);
    else set(8, QR_SIZE - 15 + i, dark);
  }
  set(8, QR_SIZE - 8, true);
  return matrix;
}

function drawQr(text) {
  const matrix = makeQrMatrix(text);
  const modules = QR_SIZE + QR_QUIET_ZONE * 2;
  qrCanvas.width = modules * QR_SCALE;
  qrCanvas.height = modules * QR_SCALE;
  qrContext.fillStyle = '#f5f2e9';
  qrContext.fillRect(0, 0, qrCanvas.width, qrCanvas.height);
  qrContext.fillStyle = '#17142e';
  matrix.forEach((row, y) => row.forEach((dark, x) => {
    if (dark) {
      qrContext.fillRect(
        (x + QR_QUIET_ZONE) * QR_SCALE,
        (y + QR_QUIET_ZONE) * QR_SCALE,
        QR_SCALE,
        QR_SCALE
      );
    }
  }));
}

function makeRoomCode() {
  return `PAR-${Math.random().toString(36).slice(2, 5).toUpperCase()}`;
}

function roomUrl() {
  const url = new URL(window.location.href);
  url.search = '';
  url.hash = '';
  url.searchParams.set('game', state.game);
  url.searchParams.set('join', state.roomCode);
  return url.toString();
}

function renderRoom() {
  const game = games[state.game];
  gameDescription.textContent = game.description;
  roomCode.textContent = state.roomCode;
  playerCount.textContent = String(state.players).padStart(2, '0');
  playerCapacity.textContent = String(game.capacity).padStart(2, '0');
  roomNumber.textContent = String(state.roomNumber).padStart(3, '0');
  drawQr(roomUrl());
}

function showToast(title, message) {
  document.querySelector('#toast-title').textContent = title;
  document.querySelector('#toast-message').textContent = message;
  toast.hidden = false;
  window.clearTimeout(toastTimer);
  toastTimer = window.setTimeout(() => { toast.hidden = true; }, 5500);
}

document.querySelectorAll('.game-card').forEach((button) => {
  button.addEventListener('click', () => {
    state.game = button.dataset.game;
    state.players = 1;
    document.querySelectorAll('.game-card').forEach((card) => {
      const selected = card === button;
      card.classList.toggle('is-selected', selected);
      card.setAttribute('aria-pressed', String(selected));
    });
    renderRoom();
  });
});

document.querySelector('#new-room').addEventListener('click', () => {
  state.roomCode = makeRoomCode();
  state.roomNumber += 1;
  state.players = 1;
  renderRoom();
});

document.querySelector('#toast-close').addEventListener('click', () => {
  toast.hidden = true;
  window.clearTimeout(toastTimer);
});

function handleJoinLink() {
  const params = new URLSearchParams(window.location.search);
  const code = params.get('join');
  const game = params.get('game');
  if (!code) return;
  if (game && Object.hasOwn(games, game)) {
    state.game = game;
    document.querySelectorAll('.game-card').forEach((card) => {
      const selected = card.dataset.game === game;
      card.classList.toggle('is-selected', selected);
      card.setAttribute('aria-pressed', String(selected));
    });
  }
  state.roomCode = code.toUpperCase();
  state.players = Math.min(games[state.game].capacity, 2);
  renderRoom();
  showToast('Tu as rejoint la salle !', `Salle ${state.roomCode} · ${games[state.game].name}`);
}

function updateClock() {
  document.querySelector('#clock').textContent = new Intl.DateTimeFormat('fr-FR', {
    hour: '2-digit',
    minute: '2-digit'
  }).format(new Date());
}

renderRoom();
handleJoinLink();
updateClock();
window.setInterval(updateClock, 60_000);

// Décor WebGL facultatif : le reste de l'interface reste utilisable sans WebGL.
async function startThreeScene() {
  try {
    const THREE = await import('https://cdn.jsdelivr.net/npm/three@0.160.0/build/three.module.js');
    const canvas = document.querySelector('#universe');
    const renderer = new THREE.WebGLRenderer({ canvas, alpha: true, antialias: true });
    renderer.setPixelRatio(Math.min(window.devicePixelRatio, 1.5));
    renderer.setSize(window.innerWidth, window.innerHeight);

    const scene = new THREE.Scene();
    const camera = new THREE.PerspectiveCamera(42, window.innerWidth / window.innerHeight, 0.1, 100);
    camera.position.z = 13;

    const group = new THREE.Group();
    scene.add(group);
    const violet = new THREE.MeshBasicMaterial({ color: 0x9785ff, wireframe: true, transparent: true, opacity: 0.24 });
    const lime = new THREE.MeshBasicMaterial({ color: 0xd3ff68, wireframe: true, transparent: true, opacity: 0.3 });
    const ring = new THREE.Mesh(new THREE.TorusGeometry(2.1, 0.012, 8, 96), violet);
    ring.position.set(4.4, 1.1, -2);
    ring.rotation.set(0.85, 0.3, -0.5);
    group.add(ring);

    const knot = new THREE.Mesh(new THREE.TorusKnotGeometry(0.68, 0.018, 100, 8, 2, 3), lime);
    knot.position.set(4.5, 1.1, -1.5);
    group.add(knot);

    const orbit = new THREE.Mesh(new THREE.IcosahedronGeometry(0.38, 1), violet);
    orbit.position.set(-5.3, -2, -1);
    group.add(orbit);

    const positions = new Float32Array(180 * 3);
    for (let i = 0; i < 180; i += 1) {
      positions[i * 3] = (Math.random() - 0.5) * 19;
      positions[i * 3 + 1] = (Math.random() - 0.5) * 12;
      positions[i * 3 + 2] = -2 - Math.random() * 8;
    }
    const starGeometry = new THREE.BufferGeometry();
    starGeometry.setAttribute('position', new THREE.BufferAttribute(positions, 3));
    const stars = new THREE.Points(
      starGeometry,
      new THREE.PointsMaterial({ color: 0xf5f2e9, size: 0.018, transparent: true, opacity: 0.55 })
    );
    scene.add(stars);

    const reduceMotion = window.matchMedia('(prefers-reduced-motion: reduce)').matches;
    let frame;
    const animate = (time) => {
      if (!reduceMotion) {
        ring.rotation.z = -0.5 + Math.sin(time * 0.00018) * 0.07;
        knot.rotation.x = time * 0.00018;
        knot.rotation.y = time * 0.00024;
        orbit.rotation.y = time * 0.00013;
      }
      renderer.render(scene, camera);
      if (!reduceMotion) frame = window.requestAnimationFrame(animate);
    };
    animate(0);

    window.addEventListener('resize', () => {
      camera.aspect = window.innerWidth / window.innerHeight;
      camera.updateProjectionMatrix();
      renderer.setSize(window.innerWidth, window.innerHeight);
    });
    document.addEventListener('visibilitychange', () => {
      if (document.hidden && frame) window.cancelAnimationFrame(frame);
      else if (!document.hidden && !reduceMotion) frame = window.requestAnimationFrame(animate);
    });
  } catch (error) {
    console.error('Three.js n’a pas pu démarrer ; l’interface 2D reste active.', error);
  }
}

startThreeScene();
