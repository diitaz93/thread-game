/*
 * Colour Decompose
 * ----------------
 * Vanilla JS + Canvas, no modules, no build step.
 *
 * Sections:
 *   1. Config & palette
 *   2. Random numbers
 *   3. Board & package rules (pure functions, no DOM)
 *   4. Scene painter (procedural pixel-art landscape)
 *   5. Level generator (package queue, solvable by construction + verified)
 *   6. Game state (placing, real-time eating, win/lose)
 *   7. Renderer (canvas, fade animation, particles, shake)
 *   8. Panel (DOM: slots, package queue, stats)
 *   9. App bootstrap, game loop & input
 *
 * Rules recap:
 *   - A pixel is removable when everything below it in its column is gone,
 *     i.e. it is the lowest remaining pixel of its column (the "frontier").
 *   - Colours arrive as packages (a colour + a pixel count) in a fixed queue.
 *     Only the next 3 packages can be placed. Placing one into a free slot
 *     reveals the next package in the queue.
 *   - A slot holding a package eats removable pixels of its colour by itself,
 *     one pixel at a time: lowest row first, left to right within a row.
 *     Eating a pixel can expose the next one above it. The slot's count
 *     drops live, and the slot frees when it reaches 0. While none of its
 *     colour is exposed, the slot waits.
 *   - Win: the image is gone. Lose: all 4 slots are full and none can eat.
 */
(function () {
  'use strict';

  // ===========================================================================
  // 1. CONFIG & PALETTE
  // ===========================================================================

  // Board size: 32x32 or 64x64. The picture is always painted at 64x64 and
  // halved for 32x32. These change with setBoardSize() when a level of the
  // other size is generated or loaded; everything reads them at call time.
  const SIZES = [32, 64];
  let W = 32;
  let H = 32;
  let N = W * H;
  // Area relative to 32x32. Package sizes and the colour minimum scale with
  // it, so a package covers the same share of the picture at either size.
  // The eating speed scales with the side length instead (see EAT_RATE).
  let AREA = 1;
  function setBoardSize(size) {
    W = H = size;
    N = size * size;
    AREA = N / 1024;
  }
  const SLOT_COUNT = 4;
  const COLUMNS = 4; // independent package columns, one under each slot
  const UPCOMING = 2; // greyed packages shown under each column's top package
  const TAU = Math.PI * 2;
  // Pixels per second, per slot, at 1x on a 64x64 image. Scaled by W / 64,
  // so a 32x32 image eats 2.5/s: the eating moves along a row at the same
  // speed on screen at either size.
  const EAT_RATE = 5;

  // Fixed 16-colour retro palette (Sweetie 16).
  const PALETTE = [
    { hex: '#1a1c2c', name: 'Ink' },
    { hex: '#5d275d', name: 'Plum' },
    { hex: '#b13e53', name: 'Crimson' },
    { hex: '#ef7d57', name: 'Coral' },
    { hex: '#ffcd75', name: 'Sun' },
    { hex: '#a7f070', name: 'Lime' },
    { hex: '#38b764', name: 'Leaf' },
    { hex: '#257179', name: 'Teal' },
    { hex: '#29366f', name: 'Navy' },
    { hex: '#3b5dc9', name: 'Cobalt' },
    { hex: '#41a6f6', name: 'Sky' },
    { hex: '#73eff7', name: 'Ice' },
    { hex: '#f4f4f4', name: 'Snow' },
    { hex: '#94b0c2', name: 'Mist' },
    { hex: '#566c86', name: 'Slate' },
    { hex: '#333c57', name: 'Shadow' },
  ];

  // peak      = [min, max] slots the known solution must use at the same
  //             time. This is the main difficulty knob: Easy always leaves
  //             two slots spare, Normal one, Hard none (a wasted slot can
  //             cost the game). Deals and pictures are retried until it fits.
  // spread    = how scattered the solution's order is across the columns
  //             (0 = dealt round-robin, so the 4 tops are always close to
  //             what the solution needs next)
  // pulls     = packages moved up near the top of a column. They're usually
  //             colours that are still buried, so they have to be parked in a
  //             slot to get past them. That's what makes slot management matter.
  // pullDist  = how many places up a column a pulled package jumps
  // minPkg/maxPkg = package size range in pixels
  // slots     = optional slot count (default SLOT_COUNT)
  const DIFFICULTIES = {
    easy: { label: 'Easy', peak: [1, 2], spread: 0.3, pulls: 3, pullDist: [3, 10], minPkg: 8, maxPkg: 24 },
    normal: { label: 'Normal', peak: [3, 3], spread: 0.9, pulls: 10, pullDist: [4, 14], minPkg: 6, maxPkg: 20 },
    hard: { label: 'Hard', peak: [4, 4], spread: 1, pulls: 16, pullDist: [5, 20], minPkg: 3, maxPkg: 14 },
  };

  // ===========================================================================
  // 2. RANDOM NUMBERS
  // ===========================================================================

  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a = (a + 0x6d2b79f5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  const Rand = {
    int: (rng, a, b) => a + Math.floor(rng() * (b - a + 1)),
    range: (rng, a, b) => a + rng() * (b - a),
    pick: (rng, arr) => arr[Math.floor(rng() * arr.length)],
  };

  // ===========================================================================
  // 3. BOARD & PACKAGE RULES (pure)
  //
  // `colours` is a Uint8Array(N) of palette indices (index = y * W + x).
  // `bottom` is an Int8Array(W): the row of the lowest remaining pixel in each
  // column, or -1 when the column is empty. Because removal always takes the
  // lowest pixel of a column, the remaining pixels of column x are exactly
  // rows 0..bottom[x].
  // ===========================================================================

  const Board = {
    fullBottom() {
      return new Int8Array(W).fill(H - 1);
    },

    remaining(bottom) {
      let n = 0;
      for (let x = 0; x < W; x++) n += bottom[x] + 1;
      return n;
    },

    isExposed(colours, bottom, c) {
      for (let x = 0; x < W; x++) {
        const y = bottom[x];
        if (y >= 0 && colours[y * W + x] === c) return true;
      }
      return false;
    },

    exposedCounts(colours, bottom) {
      const counts = new Array(PALETTE.length).fill(0);
      for (let x = 0; x < W; x++) {
        const y = bottom[x];
        if (y >= 0) counts[colours[y * W + x]]++;
      }
      return counts;
    },

    exposedColours(colours, bottom) {
      const counts = Board.exposedCounts(colours, bottom);
      const list = [];
      for (let c = 0; c < counts.length; c++) if (counts[c] > 0) list.push(c);
      return list;
    },

    remainingCounts(colours, bottom) {
      const counts = new Array(PALETTE.length).fill(0);
      for (let x = 0; x < W; x++) {
        for (let y = 0; y <= bottom[x]; y++) counts[colours[y * W + x]]++;
      }
      return counts;
    },

    /**
     * Remove up to `budget` removable pixels of colour c, always taking the
     * lowest one first (ties: leftmost). Mutates `bottom`. Removed pixel
     * indices are pushed to `out` in removal order. Returns the count.
     */
    removeColour(colours, bottom, c, budget, out) {
      let n = 0;
      while (n < budget) {
        let bx = -1;
        let by = -1;
        for (let x = 0; x < W; x++) {
          const y = bottom[x];
          if (y > by && colours[y * W + x] === c) {
            bx = x;
            by = y;
          }
        }
        if (bx < 0) break;
        if (out) out.push(by * W + bx);
        bottom[bx] = by - 1;
        n++;
      }
      return n;
    },

    /** How many pixels a use of colour c with this budget would remove now. */
    reach(colours, bottom, c, budget, out) {
      return Board.removeColour(colours, bottom.slice(), c, budget, out || null);
    },
  };

  // Package & slot rules on a plain state object, shared by the generator,
  // the tests and the game. A level has `queue`, an array of packages
  // { c, n, plan, col } (plan = position in the known solution), and
  // `columns`, one array of queue indices per column, top first. Only the top
  // package of each column can be placed; the columns are independent.
  const Rules = {
    newState(queueLength, columns, slotCount = SLOT_COUNT) {
      return {
        bottom: Board.fullBottom(),
        slots: new Array(slotCount).fill(null),
        placed: new Uint8Array(queueLength),
        placedCount: 0,
        cols: columns, // static, shared (never mutated)
      };
    },

    clone(s) {
      return {
        bottom: s.bottom.slice(),
        slots: s.slots.map((sl) => sl && Object.assign({}, sl)),
        placed: s.placed.slice(),
        placedCount: s.placedCount,
        cols: s.cols,
      };
    },

    /** Position of the top unplaced package in column b (= its length if empty). */
    topPos(s, b) {
      const col = s.cols[b];
      let i = 0;
      while (i < col.length && s.placed[col[i]]) i++;
      return i;
    },

    /** Queue index of column b's top package, or -1 if the column is empty. */
    top(s, b) {
      const i = Rules.topPos(s, b);
      return i < s.cols[b].length ? s.cols[b][i] : -1;
    },

    /** Queue indices of the packages that can be placed right now. */
    visible(s) {
      const out = [];
      for (let b = 0; b < s.cols.length; b++) {
        const k = Rules.top(s, b);
        if (k >= 0) out.push(k);
      }
      return out;
    },

    freeSlot(s) {
      return s.slots.indexOf(null);
    },

    canPlace(s, k) {
      return Rules.freeSlot(s) >= 0 && Rules.visible(s).indexOf(k) >= 0;
    },

    /** Put package k in the first free slot. Returns the slot index or -1. */
    place(queue, s, k) {
      if (!Rules.canPlace(s, k)) return -1;
      const i = Rules.freeSlot(s);
      s.slots[i] = { k, c: queue[k].c, left: queue[k].n, total: queue[k].n };
      s.placed[k] = 1;
      s.placedCount++;
      return i;
    },

    canEat(colours, s, i) {
      const sl = s.slots[i];
      return !!sl && Board.isExposed(colours, s.bottom, sl.c);
    },

    canProgress(colours, s) {
      for (let i = 0; i < s.slots.length; i++) if (Rules.canEat(colours, s, i)) return true;
      return false;
    },

    /**
     * One tick: every slot that can eats one pixel (lowest row first, then
     * leftmost). Eaten pixel indices go to `removed`, slots that just emptied
     * go to `finished`. Returns the number of pixels eaten.
     */
    step(colours, s, removed, finished) {
      let n = 0;
      for (let i = 0; i < s.slots.length; i++) {
        const sl = s.slots[i];
        if (!sl) continue;
        if (Board.removeColour(colours, s.bottom, sl.c, 1, removed)) {
          n++;
          sl.left--;
          if (sl.left === 0) {
            s.slots[i] = null;
            if (finished) finished.push(i);
          }
        }
      }
      return n;
    },

    status(colours, s) {
      if (Board.remaining(s.bottom) === 0) return 'won';
      const noRoom = Rules.freeSlot(s) < 0 || s.placedCount === s.placed.length;
      if (noRoom && !Rules.canProgress(colours, s)) return 'lost';
      return 'playing';
    },
  };

  // ===========================================================================
  // 4. SCENE PAINTER
  //
  // Paints one of several scene types at 64x64: landscapes (sky, sun/moon,
  // clouds, mountains, hills, trees or water), a village, a city at night, a
  // lighthouse coast, a mountain lake with its reflection, pyramids, or an
  // island. Pictures may be mirrored, then are halved to the 32x32 board.
  // The picture is used as-is: the generator fits the package sizes to it,
  // never the other way round.
  // ===========================================================================

  const PW = 64; // painting resolution
  const PH = 64;
  const PN = PW * PH;

  const THEMES = [
    { name: 'Meadow', skyA: 10, skyB: 11, orb: 4, cloud: 12, far: 14, near: 6, low: 5, detail: 7, kind: 'land', tree: 'pine', snow: true },
    { name: 'Sunset lake', skyA: 1, skyB: 2, orb: 4, cloud: 3, far: 15, near: 0, low: 8, detail: 4, kind: 'water' },
    { name: 'Moonlit bay', skyA: 0, skyB: 8, orb: 12, cloud: 14, far: 15, near: 7, low: 9, detail: 12, kind: 'water' },
    { name: 'Desert', skyA: 10, skyB: 11, orb: 12, cloud: null, far: 2, near: 3, low: 4, detail: 15, kind: 'land', tree: 'cactus' },
    { name: 'Dawn forest', skyA: 13, skyB: 4, orb: 3, cloud: 12, far: 14, near: 7, low: 6, detail: 0, kind: 'land', tree: 'pine' },
    { name: 'Tundra', skyA: 8, skyB: 9, orb: 11, cloud: 12, far: 13, near: 14, low: 12, detail: 7, kind: 'land', tree: 'pine', snow: true },
  ];

  /** 1D midpoint displacement: returns PW integer heights. */
  function ridgeLine(rng, base, amp, rough) {
    const size = 64;
    const h = new Array(size + 1);
    h[0] = base + Rand.range(rng, -amp, amp);
    h[size] = base + Rand.range(rng, -amp, amp);
    let step = size;
    let scale = amp;
    while (step > 1) {
      const half = step / 2;
      for (let i = half; i < size; i += step) {
        h[i] = (h[i - half] + h[i + half]) / 2 + Rand.range(rng, -scale, scale);
      }
      step = half;
      scale *= rough;
    }
    return h.slice(0, PW).map(Math.round);
  }

  function paintLandscape(rng) {
    const th = Rand.pick(rng, THEMES);
    const px = new Uint8Array(PN);
    const put = (x, y, c) => {
      if (x >= 0 && x < PW && y >= 0 && y < PH) px[y * PW + x] = c;
    };

    // Sky: two bands separated by a wavy line.
    const sb = Rand.int(rng, 16, 28);
    const sa = Rand.range(rng, 0.6, 2.2);
    const sf = Rand.range(rng, 0.08, 0.22);
    const sp = Rand.range(rng, 0, TAU);
    for (let y = 0; y < PH; y++) {
      for (let x = 0; x < PW; x++) {
        px[y * PW + x] = y < sb + Math.round(sa * Math.sin(x * sf + sp)) ? th.skyA : th.skyB;
      }
    }

    // Sun or moon.
    const ox = Rand.int(rng, 9, 54);
    const oy = Rand.int(rng, 8, 20);
    const orr = Rand.int(rng, 4, 7);
    for (let y = -orr; y <= orr; y++) {
      for (let x = -orr; x <= orr; x++) {
        if (x * x + y * y <= orr * orr + orr * 0.8) put(ox + x, oy + y, th.orb);
      }
    }

    // Clouds: overlapping ellipses with flat bottoms.
    if (th.cloud !== null && rng() < 0.8) {
      const count = Rand.int(rng, 1, 3);
      for (let k = 0; k < count; k++) {
        const cx = Rand.int(rng, 4, 59);
        const cy = Rand.int(rng, 7, 24);
        const parts = Rand.int(rng, 2, 4);
        let ex = cx - parts * 3;
        for (let p = 0; p < parts; p++) {
          const rx = Rand.int(rng, 3, 6);
          const ry = Rand.int(rng, 2, 4);
          const ey = cy - ry + 2;
          for (let y = -ry; y <= ry; y++) {
            for (let x = -rx; x <= rx; x++) {
              if ((x * x) / (rx * rx) + (y * y) / (ry * ry) <= 1 && ey + y <= cy + 1) {
                put(ex + x, ey + y, th.cloud);
              }
            }
          }
          ex += Rand.int(rng, 4, 6);
        }
      }
    }

    const horizon = th.kind === 'water' ? Rand.int(rng, 44, 50) : PH;

    // Far mountains (+ snow caps).
    // Normalise the ridge so peaks and valleys always land in a sensible band.
    const rawRidge = ridgeLine(rng, 0, 10, Rand.range(rng, 0.5, 0.62));
    const rMin = Math.min.apply(null, rawRidge);
    const rMax = Math.max.apply(null, rawRidge);
    const peakY = Rand.int(rng, 12, 22);
    const valleyY = Rand.int(rng, 30, 38);
    const far = rawRidge.map((v) => Math.round(peakY + ((v - rMin) / (rMax - rMin || 1)) * (valleyY - peakY)));
    const peak = Math.min.apply(null, far);
    const snowLine = Math.max(peak, 6) + Rand.int(rng, 3, 6);
    for (let x = 0; x < PW; x++) {
      const top = Math.max(6, Math.min(far[x], horizon - 1));
      for (let y = top; y < horizon; y++) {
        const snowy = th.snow && y < snowLine + (x % 3 === 0 ? 1 : 0);
        put(x, y, snowy ? th.cloud : th.far);
      }
    }

    // Near hills: smooth sine sum.
    const nearBase = th.kind === 'water' ? horizon - Rand.int(rng, 4, 9) : Rand.int(rng, 40, 47);
    const f1 = Rand.range(rng, 0.05, 0.12);
    const f2 = Rand.range(rng, 0.15, 0.3);
    const p1 = Rand.range(rng, 0, TAU);
    const p2 = Rand.range(rng, 0, TAU);
    const a1 = Rand.range(rng, 2, 5);
    const a2 = Rand.range(rng, 0.5, 1.5);
    for (let x = 0; x < PW; x++) {
      const top = Math.round(nearBase + a1 * Math.sin(x * f1 + p1) + a2 * Math.sin(x * f2 + p2));
      for (let y = Math.max(top, 8); y < horizon; y++) put(x, y, th.near);
    }

    // Small features are kept connected to a big region of their own colour
    // in the same column (reflection pillar, trees rising from a foreground
    // strip). That way, eating the big region carries on into the feature,
    // which gives bigger, more satisfying packages.
    if (th.kind === 'water') {
      for (let y = horizon; y < PH; y++) for (let x = 0; x < PW; x++) put(x, y, th.low);
      // Reflection: one connected, shimmering pillar widening towards the viewer.
      for (let y = horizon; y < PH; y++) {
        const w = Math.floor((y - horizon) * 0.3) + ((y - horizon) % 2 ? 0 : 1) + Rand.int(rng, 0, 1);
        const shift = Rand.int(rng, -1, 1);
        for (let x = ox - w + shift; x <= ox + w + shift; x++) put(x, y, th.detail);
        put(ox, y, th.detail);
      }
    } else {
      // Middle field band.
      const fb = Rand.int(rng, 48, 52);
      const ff = Rand.range(rng, 0.08, 0.2);
      const fp = Rand.range(rng, 0, TAU);
      for (let x = 0; x < PW; x++) {
        const top = Math.round(fb + 1.5 * Math.sin(x * ff + fp));
        for (let y = top; y < PH; y++) put(x, y, th.low);
      }
      // Foreground strip in the detail colour; trees/cacti rise out of it.
      const gb = Rand.int(rng, 57, 60);
      const gf = Rand.range(rng, 0.1, 0.25);
      const gp = Rand.range(rng, 0, TAU);
      const ground = [];
      for (let x = 0; x < PW; x++) {
        ground[x] = Math.round(gb + 1.2 * Math.sin(x * gf + gp));
        for (let y = ground[x]; y < PH; y++) put(x, y, th.detail);
      }
      const count = Rand.int(rng, 3, 7);
      for (let k = 0; k < count; k++) {
        const tx = Rand.int(rng, 2, 61);
        const base = ground[tx];
        if (th.tree === 'cactus') {
          const h = Rand.int(rng, 6, 10);
          for (let y = base - h; y <= base; y++) {
            put(tx, y, th.detail);
            put(tx + 1, y, th.detail);
          }
          const armY = base - h + Rand.int(rng, 2, 3);
          for (let i = 1; i <= 2; i++) put(tx - i, armY + 1, th.detail);
          for (let y = armY - 2; y <= armY + 1; y++) put(tx - 2, y, th.detail);
          const armY2 = armY + Rand.int(rng, 1, 2);
          for (let i = 2; i <= 3; i++) put(tx + i, armY2 + 1, th.detail);
          for (let y = armY2 - 2; y <= armY2 + 1; y++) put(tx + 3, y, th.detail);
        } else {
          const h = Rand.int(rng, 9, 17);
          for (let i = 0; i <= h; i++) {
            const y = base - h + i;
            // Layered pine: width grows in steps, with a 1px trunk at the bottom.
            const half = i >= h - 1 ? 0 : Math.round((i % 4) * 0.5 + i * 0.25);
            for (let x = tx - half; x <= tx + half; x++) put(x, y, th.detail);
          }
        }
      }
    }

    return { px, name: th.name };
  }

  // ---------------------------------------------------------------------------
  // Scene types beyond the landscapes. All painted at 64x64 with details at
  // least 2px thick, so they survive halving to 32x32. Palette indices:
  //   0 Ink  1 Plum  2 Crimson  3 Coral  4 Sun  5 Lime  6 Leaf  7 Teal
  //   8 Navy 9 Cobalt 10 Sky 11 Ice 12 Snow 13 Mist 14 Slate 15 Shadow
  // ---------------------------------------------------------------------------

  /** A blank 64x64 canvas with small drawing helpers. */
  function newCanvas() {
    const px = new Uint8Array(PN);
    const put = (x, y, c) => {
      x = Math.round(x);
      y = Math.round(y);
      if (x >= 0 && x < PW && y >= 0 && y < PH) px[y * PW + x] = c;
    };
    const cv = {
      px,
      put,
      /** Filled rectangle, inclusive corners. */
      rect(x0, y0, x1, y1, c) {
        for (let y = Math.round(y0); y <= y1; y++) for (let x = Math.round(x0); x <= x1; x++) put(x, y, c);
      },
      disc(cx, cy, r, c) {
        for (let dy = -r; dy <= r; dy++) for (let dx = -r; dx <= r; dx++) if (dx * dx + dy * dy <= r * r + r * 0.8) put(cx + dx, cy + dy, c);
      },
      /** Isosceles triangle pointing up: apex (cx, top), base row `bottom`. */
      tri(cx, top, bottom, halfBase, c) {
        for (let y = top; y <= bottom; y++) {
          const h = Math.round(((y - top) / Math.max(1, bottom - top)) * halfBase);
          cv.rect(cx - h, y, cx + h, y, c);
        }
      },
      /** Two-band sky split by a wavy line around row y0..y1. */
      sky(rng, a, b, y0, y1) {
        const sb = Rand.int(rng, y0, y1);
        const amp = Rand.range(rng, 0.6, 2.2);
        const f = Rand.range(rng, 0.08, 0.22);
        const ph = Rand.range(rng, 0, TAU);
        for (let y = 0; y < PH; y++)
          for (let x = 0; x < PW; x++) px[y * PW + x] = y < sb + Math.round(amp * Math.sin(x * f + ph)) ? a : b;
        return sb;
      },
      /** Puffy cloud with a flat bottom at row cy+1. */
      cloud(rng, cx, cy, c) {
        const parts = Rand.int(rng, 2, 4);
        let ex = cx - parts * 3;
        for (let p = 0; p < parts; p++) {
          const rx = Rand.int(rng, 3, 6);
          const ry = Rand.int(rng, 2, 4);
          const ey = cy - ry + 2;
          for (let y = -ry; y <= ry; y++)
            for (let x = -rx; x <= rx; x++)
              if ((x * x) / (rx * rx) + (y * y) / (ry * ry) <= 1 && ey + y <= cy + 1) put(ex + x, ey + y, c);
          ex += Rand.int(rng, 4, 6);
        }
      },
      /** Short 2px-thick wave dashes over rows y0..y1. */
      waves(rng, y0, y1, c, avoid) {
        for (let y = y0; y < y1; y += Rand.int(rng, 4, 6)) {
          const n = Rand.int(rng, 2, 4);
          for (let k = 0; k < n; k++) {
            const x = Rand.int(rng, 0, PW - 8);
            const len = Rand.int(rng, 4, 10);
            for (let i = 0; i < len; i++) if (!avoid || !avoid(x + i, y)) cv.rect(x + i, y, x + i, y + 1, c);
          }
        }
      },
      /** Thick line from (x0,y0) to (x1,y1). */
      line(x0, y0, x1, y1, w, c) {
        const steps = Math.max(Math.abs(x1 - x0), Math.abs(y1 - y0), 1);
        for (let i = 0; i <= steps; i++) {
          const x = x0 + ((x1 - x0) * i) / steps;
          const y = y0 + ((y1 - y0) * i) / steps;
          cv.rect(x - (w >> 1), y - (w >> 1), x - (w >> 1) + w - 1, y - (w >> 1) + w - 1, c);
        }
      },
    };
    return cv;
  }

  /** Smooth hill line: base + two sines. */
  function hillLine(rng, base, a1, a2) {
    const f1 = Rand.range(rng, 0.05, 0.12);
    const f2 = Rand.range(rng, 0.15, 0.3);
    const p1 = Rand.range(rng, 0, TAU);
    const p2 = Rand.range(rng, 0, TAU);
    const out = [];
    for (let x = 0; x < PW; x++) out.push(Math.round(base + a1 * Math.sin(x * f1 + p1) + a2 * Math.sin(x * f2 + p2)));
    return out;
  }

  function paintVillage(rng) {
    const cv = newCanvas();
    const SKY = 10, ICE = 11, SUN = 4, SNOW = 12, LEAF = 6, LIME = 5, ROOF = 2, DARK = 15;
    cv.sky(rng, SKY, ICE, 14, 22);
    cv.disc(Rand.int(rng, 8, 56), Rand.int(rng, 6, 12), Rand.int(rng, 4, 6), SUN);
    for (let k = Rand.int(rng, 1, 2); k > 0; k--) cv.cloud(rng, Rand.int(rng, 6, 58), Rand.int(rng, 6, 18), SNOW);

    // Hills, then the field with furrows.
    const hill = hillLine(rng, Rand.int(rng, 28, 34), Rand.range(rng, 2, 5), Rand.range(rng, 0.5, 1.5));
    for (let x = 0; x < PW; x++) cv.rect(x, hill[x], x, PH - 1, LEAF);
    const fy = Rand.int(rng, 40, 44);
    const field = hillLine(rng, fy, 1.5, 0.5);
    for (let x = 0; x < PW; x++) cv.rect(x, field[x], x, PH - 1, LIME);
    for (let y = fy + 6; y < PH - 1; y += 6) {
      for (let x = 0; x < PW; x += Rand.int(rng, 8, 14)) cv.rect(x, y, x + Rand.int(rng, 4, 8), y + 1, LEAF);
    }

    // Plan the houses first (even coordinates so details survive halving).
    const houses = [];
    let x = 2 * Rand.int(rng, 1, 5);
    while (x < PW - 14 && houses.length < 4) {
      const w = 4 * Rand.int(rng, 3, 4);
      const h = 2 * Rand.int(rng, 4, 6);
      const base = 2 * Math.floor((field[Math.min(PW - 1, x + (w >> 1))] + Rand.int(rng, 2, 5)) / 2) + 1;
      houses.push({ x, w, h, base });
      x += w + 2 * Rand.int(rng, 3, 7);
    }

    // Dirt path from the bottom edge up to one house's door.
    if (houses.length) {
      const hs = Rand.pick(rng, houses);
      let p = Rand.int(rng, 10, 54);
      const tx = hs.x + (hs.w >> 1);
      for (let y = PH - 1; y > hs.base - 2; y--) {
        p += Math.sign(tx - p) * (rng() < 0.6 ? 1 : 0);
        cv.rect(p - 2, y, p + 2, y, SUN);
      }
    }

    // Houses: white walls, red roof, dark door and windows.
    for (const hs of houses) {
      const top = hs.base - hs.h + 1;
      cv.rect(hs.x, top, hs.x + hs.w - 1, hs.base, SNOW);
      const cx = hs.x + (hs.w >> 1);
      cv.tri(cx, top - (hs.w >> 1) - 2, top - 1, (hs.w >> 1) + 2, ROOF);
      cv.rect(cx - 2, hs.base - 5, cx + 1, hs.base, DARK); // door
      if (hs.w >= 16) {
        cv.rect(hs.x + 2, top + 2, hs.x + 3, top + 3, DARK);
        cv.rect(hs.x + hs.w - 4, top + 2, hs.x + hs.w - 3, top + 3, DARK);
      }
    }

    // Round trees, with their canopy inside the light field.
    for (let k = Rand.int(rng, 2, 4); k > 0; k--) {
      const tx = 2 * Rand.int(rng, 2, 30);
      if (houses.some((hs) => tx > hs.x - 6 && tx < hs.x + hs.w + 6)) continue;
      const base = Math.min(PH - 2, field[tx] + Rand.int(rng, 14, 18));
      cv.rect(tx, base - 4, tx + 1, base, DARK);
      cv.disc(tx, base - 8, 4, LEAF);
    }
    return { px: cv.px, name: 'Village' };
  }

  function paintCity(rng) {
    const cv = newCanvas();
    const INK = 0, NAVY = 8, SNOW = 12, PLUM = 1, FAR = 15, NEAR = 14, LIT = 4;
    const sb = cv.sky(rng, INK, NAVY, 22, 30);
    const mx = Rand.int(rng, 8, 56);
    const my = Rand.int(rng, 7, 14);
    // Stars (2x2 so they survive halving), away from the moon.
    for (let k = Rand.int(rng, 10, 18); k > 0; k--) {
      const sx = 2 * Rand.int(rng, 0, 31);
      const sy = 2 * Rand.int(rng, 0, Math.floor((sb - 4) / 2));
      if (Math.abs(sx - mx) < 9 && Math.abs(sy - my) < 9) continue;
      cv.rect(sx, sy, sx + 1, sy + 1, SNOW);
    }
    cv.disc(mx, my, Rand.int(rng, 4, 6), SNOW);
    // Glow on the horizon.
    const hz = Rand.int(rng, 36, 42);
    const glow = hillLine(rng, hz - 6, 1.5, 1);
    for (let x = 0; x < PW; x++) cv.rect(x, glow[x], x, PH - 1, PLUM);

    // Two rows of buildings with lit windows.
    const row = (top0, top1, w0, w1, c, litP) => {
      let x = -Rand.int(rng, 0, 4);
      while (x < PW) {
        const w = 2 * Rand.int(rng, w0, w1);
        const top = 2 * Rand.int(rng, top0, top1);
        cv.rect(x, top, x + w - 1, PH - 1, c);
        if (rng() < 0.3) cv.rect(x + (w >> 1) - 1, top - 4, x + (w >> 1), top - 1, c); // antenna
        for (let wy = top + 3; wy < PH - 6; wy += 4)
          for (let wx = x + 2; wx < x + w - 2; wx += 4) if (rng() < litP) cv.rect(wx, wy, wx + 1, wy + 1, LIT);
        x += w + (rng() < 0.3 ? 2 : 0);
      }
    };
    row(10, 17, 3, 5, FAR, 0.15);
    row(17, 24, 4, 7, NEAR, 0.4);
    cv.rect(0, PH - 4, PW - 1, PH - 1, INK); // street
    return { px: cv.px, name: 'City night' };
  }

  function paintLighthouse(rng) {
    const cv = newCanvas();
    const SKY = 10, ICE = 11, SUN = 4, SNOW = 12, SEA = 9, ROCK = 14, GRASS = 6, RED = 2;
    cv.sky(rng, SKY, ICE, 12, 20);
    cv.disc(Rand.int(rng, 34, 56), Rand.int(rng, 6, 14), Rand.int(rng, 4, 6), SUN);
    for (let k = Rand.int(rng, 1, 2); k > 0; k--) cv.cloud(rng, Rand.int(rng, 20, 60), Rand.int(rng, 6, 18), SNOW);
    const hz = Rand.int(rng, 32, 38);
    cv.rect(0, hz, PW - 1, PH - 1, SEA);

    // Cliff on the left, sloping into the sea.
    const cw = Rand.int(rng, 22, 30);
    const ct = Rand.int(rng, 26, 32);
    const cliffTop = [];
    for (let x = 0; x < PW; x++) {
      cliffTop[x] = x < cw ? ct + Math.max(0, x - (cw - 10)) * 2 + (x % 5 === 0 ? 1 : 0) : PH;
      if (cliffTop[x] < PH) cv.rect(x, cliffTop[x], x, PH - 1, ROCK);
    }
    for (let x = 0; x < cw - 10; x++) cv.rect(x, cliffTop[x], x, cliffTop[x] + 2, GRASS);
    cv.waves(rng, hz + 3, PH - 1, ICE, (x, y) => x < cw && y >= cliffTop[x]);

    // Lighthouse: red/white stripes, yellow lamp, red roof.
    const lx = Rand.int(rng, 6, Math.max(7, cw - 16));
    const base = cliffTop[lx];
    const h = Math.min(Rand.int(rng, 18, 22), base - 12); // keep the roof in frame
    for (let y = base - h; y < base; y++) {
      const t = (y - (base - h)) / h;
      const half = Math.round(3 + t);
      const stripe = Math.floor((base - y) / 4) % 2 === 0 ? RED : SNOW;
      cv.rect(lx - half, y, lx + half, y, stripe);
    }
    cv.rect(lx - 3, base - h - 4, lx + 3, base - h - 1, SUN);
    cv.tri(lx, base - h - 8, base - h - 5, 4, RED);

    // Sailboat.
    const bx = Rand.int(rng, cw + 6, PW - 14);
    const by = Rand.int(rng, hz + 8, Math.min(PH - 6, hz + 18));
    for (let i = 0; i < 4; i++) cv.rect(bx - 6 + i, by + i, bx + 6 - i, by + i, RED);
    cv.rect(bx, by - 12, bx + 1, by - 1, ROCK);
    for (let i = 0; i < 10; i++) cv.rect(bx + 2, by - 11 + i, bx + 2 + Math.round(i * 0.6), by - 11 + i, SNOW);
    return { px: cv.px, name: 'Lighthouse' };
  }

  function paintLake(rng) {
    const cv = newCanvas();
    const sunset = rng() < 0.5;
    const A = sunset ? 1 : 10, B = sunset ? 3 : 11, SUN = sunset ? 4 : 12;
    const MTN = 14, SNOW = 12, PINE = 7, WATER = sunset ? 8 : 9;
    cv.sky(rng, A, B, 14, 22);
    cv.disc(Rand.int(rng, 8, 56), Rand.int(rng, 6, 12), Rand.int(rng, 4, 5), SUN);
    const hz = Rand.int(rng, 36, 40);

    // Mountains with snow caps.
    const raw = ridgeLine(rng, 0, 10, Rand.range(rng, 0.5, 0.62));
    const lo = Math.min.apply(null, raw);
    const hi = Math.max.apply(null, raw);
    const peak = Rand.int(rng, 10, 16);
    const valley = Rand.int(rng, 26, 32);
    const snowLine = peak + Rand.int(rng, 4, 6);
    for (let x = 0; x < PW; x++) {
      const top = Math.round(peak + ((raw[x] - lo) / (hi - lo || 1)) * (valley - peak));
      for (let y = top; y < hz; y++) cv.put(x, y, y < snowLine + (x % 3 === 0 ? 1 : 0) ? SNOW : MTN);
    }
    // Pine shoreline.
    for (let tx = Rand.int(rng, 0, 4); tx < PW; tx += Rand.int(rng, 4, 7)) {
      const th = Rand.int(rng, 6, 12);
      for (let i = 0; i <= th; i++) {
        const half = Math.round(i * 0.35);
        cv.rect(tx - half, hz - th + i, tx + half, hz - th + i, PINE);
      }
    }
    // Water with a rippled mirror image of everything above the shore.
    for (let y = hz; y < PH; y++) {
      const src = hz - (y - hz) - 1;
      for (let x = 0; x < PW; x++) {
        const c = src >= 0 ? cv.px[src * PW + x] : WATER;
        const ripple = (y - hz) % 4 === 3 || c === A || c === B;
        cv.px[y * PW + x] = ripple ? WATER : c;
      }
    }
    return { px: cv.px, name: 'Mountain lake' };
  }

  function paintPyramids(rng) {
    const cv = newCanvas();
    const SKY = 10, ICE = 11, SUN = 12, DUNE = 3, LIT = 4, SHADE = 2, CACTUS = 6;
    cv.sky(rng, SKY, ICE, 16, 24);
    cv.disc(Rand.int(rng, 8, 56), Rand.int(rng, 6, 12), Rand.int(rng, 4, 6), SUN);
    const dune = hillLine(rng, Rand.int(rng, 32, 36), Rand.range(rng, 2, 4), 1);
    for (let x = 0; x < PW; x++) cv.rect(x, dune[x], x, PH - 1, DUNE);

    // Pyramids, back to front: lit left face, shaded right face.
    const n = Rand.int(rng, 2, 3);
    const groundY = Rand.int(rng, 48, 52);
    for (let k = 0; k < n; k++) {
      const half = Rand.int(rng, 9, 16);
      const cx = Rand.int(rng, half - 4, PW - half + 4);
      const base = groundY - Rand.int(rng, 0, 4) + k * 2;
      for (let y = base - half; y <= base; y++) {
        const w = y - (base - half);
        cv.rect(cx - w, y, cx, y, LIT);
        cv.rect(cx + 1, y, cx + w, y, SHADE);
      }
    }
    const ground = hillLine(rng, groundY + 2, 1.2, 0.5);
    for (let x = 0; x < PW; x++) cv.rect(x, ground[x], x, PH - 1, LIT);
    // Cacti.
    for (let k = Rand.int(rng, 2, 4); k > 0; k--) {
      const tx = Rand.int(rng, 2, 60);
      const base = ground[tx] + Rand.int(rng, 3, 8);
      const h = Rand.int(rng, 6, 10);
      cv.rect(tx, base - h, tx + 1, base, CACTUS);
      cv.rect(tx - 3, base - h + 3, tx - 2, base - h + 5, CACTUS);
      cv.rect(tx - 3, base - h + 5, tx, base - h + 6, CACTUS);
    }
    return { px: cv.px, name: 'Pyramids' };
  }

  function paintIsland(rng) {
    const cv = newCanvas();
    const SKY = 10, ICE = 11, SUN = 4, SNOW = 12, SEA = 9, SAND = 4, TRUNK = 3, LEAF = 6, NUT = 15;
    cv.sky(rng, SKY, ICE, 10, 18);
    cv.disc(Rand.int(rng, 8, 56), Rand.int(rng, 6, 12), Rand.int(rng, 4, 6), SUN);
    for (let k = Rand.int(rng, 1, 3); k > 0; k--) cv.cloud(rng, Rand.int(rng, 6, 58), Rand.int(rng, 6, 20), SNOW);
    const hz = Rand.int(rng, 28, 34);
    cv.rect(0, hz, PW - 1, PH - 1, SEA);

    // Island: a sandy dome.
    const ix = Rand.int(rng, 22, 42);
    const iy = Rand.int(rng, 50, 54);
    const rx = Rand.int(rng, 16, 22);
    const ry = Rand.int(rng, 6, 9);
    for (let y = iy - ry; y <= Math.min(PH - 1, iy + 2); y++)
      for (let x = ix - rx; x <= ix + rx; x++)
        if (((x - ix) * (x - ix)) / (rx * rx) + ((y - iy) * (y - iy)) / (ry * ry) <= 1) cv.put(x, y, SAND);
    cv.waves(rng, hz + 3, PH - 1, ICE, (x, y) => cv.px[y * PW + x] === SAND);

    // Palm trees: curved trunk, drooping fronds, coconuts.
    const palms = Rand.int(rng, 1, 2);
    for (let p = 0; p < palms; p++) {
      const bx = ix + Rand.int(rng, -rx + 6, rx - 6);
      const by = iy - ry + 2;
      const h = Rand.int(rng, 16, 22);
      const bend = Rand.range(rng, -6, 6);
      let tx = bx;
      let ty = by;
      for (let i = 0; i <= h; i++) {
        tx = bx + Math.round((bend * i * i) / (h * h));
        ty = by - i;
        cv.rect(tx - 1, ty, tx + 1, ty, TRUNK);
      }
      for (const a of [-2.8, -2.2, -1.6, -1.0, -0.35]) {
        const len = Rand.int(rng, 9, 13);
        for (let t = 0; t <= len; t++) {
          const fx = tx + Math.cos(a) * t;
          const fy = ty + Math.sin(a) * t + (t * t) / 12;
          cv.rect(fx - 1, fy - 1, fx, fy, LEAF);
        }
      }
      cv.rect(tx - 2, ty + 1, tx - 1, ty + 2, NUT);
      cv.rect(tx + 1, ty + 1, tx + 2, ty + 2, NUT);
    }
    return { px: cv.px, name: 'Island' };
  }

  const SCENES = [
    paintLandscape,
    paintVillage,
    paintCity,
    paintLighthouse,
    paintLake,
    paintPyramids,
    paintIsland,
  ];

  /** Pick a scene type, maybe mirror it, and halve it to the 32x32 board. */
  function paintScene(rng) {
    const scene = Rand.pick(rng, SCENES)(rng);
    if (rng() < 0.5) {
      for (let y = 0; y < PH; y++) {
        const row = scene.px.subarray(y * PW, (y + 1) * PW);
        row.reverse();
      }
    }
    return { pixels: W === PW ? scene.px : halve(scene.px), theme: scene.name };
  }

  /**
   * 64x64 -> 32x32: each 2x2 block becomes its most common colour. Ties go to
   * the colour that is rarer in the whole picture, so thin details (tree
   * tips, the edge of the sun) survive instead of melting into the sky.
   */
  function halve(px) {
    const total = new Array(PALETTE.length).fill(0);
    for (let i = 0; i < PN; i++) total[px[i]]++;
    const out = new Uint8Array(N);
    const votes = new Array(PALETTE.length).fill(0);
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) {
        const cells = [
          px[2 * y * PW + 2 * x],
          px[2 * y * PW + 2 * x + 1],
          px[(2 * y + 1) * PW + 2 * x],
          px[(2 * y + 1) * PW + 2 * x + 1],
        ];
        for (const c of cells) votes[c]++;
        let best = cells[0];
        for (const c of cells) {
          if (votes[c] > votes[best] || (votes[c] === votes[best] && total[c] < total[best])) best = c;
        }
        for (const c of cells) votes[c] = 0;
        out[y * W + x] = best;
      }
    }
    return out;
  }

  // ===========================================================================
  // 5. LEVEL GENERATOR
  //
  // Package sizes are free to vary, so the picture itself never needs to be
  // modified to be solvable. The planner plays the picture with one slot:
  // it picks an exposed colour (preferring the lowest one, so the frontier
  // stays level) and makes a package no bigger than the number of pixels that
  // colour can reach right now, counting the ones that get exposed as it eats.
  // So every package in the plan drains completely the moment it's placed, and
  // the plan can never wait or get stuck.
  //
  // The plan is dealt into 4 columns in order, so following the plan only
  // ever needs column tops. Then a few packages needed much later are moved
  // up near the top of a column. Those have to be parked in slots until their
  // colour is exposed, which is where the puzzle comes from.
  //
  // Every level is then played with the real rules using the solution
  // strategy: whenever nothing is eating, place the column top that comes
  // earliest in the plan. Levels this strategy can't clear are thrown away,
  // so every level is winnable.
  // ===========================================================================

  function planPackages(colours, diff, rng) {
    const bottom = Board.fullBottom();
    const plan = [];
    let left = N;
    const lowest = new Array(PALETTE.length);
    while (left > 0) {
      lowest.fill(-1);
      for (let x = 0; x < W; x++) {
        const y = bottom[x];
        if (y >= 0) {
          const k = colours[y * W + x];
          if (y > lowest[k]) lowest[k] = y;
        }
      }
      let best = -1;
      let bestScore = -Infinity;
      let bestReach = 0;
      for (const c of Board.exposedColours(colours, bottom)) {
        const r = Board.reach(colours, bottom, c, diff.maxPkg);
        const score = lowest[c] + Math.min(r, 20 * AREA) / (4 * AREA) + rng() * 2;
        if (score > bestScore) {
          bestScore = score;
          best = c;
          bestReach = r;
        }
      }
      const n = Math.min(bestReach, Rand.int(rng, diff.minPkg, diff.maxPkg));
      Board.removeColour(colours, bottom, best, n, null);
      left -= n;
      // Back-to-back packages of one colour drain exactly like one bigger one.
      const prev = plan[plan.length - 1];
      if (prev && prev.c === best && prev.n + n <= diff.maxPkg) prev.n += n;
      else plan.push({ c: best, n });
    }
    return plan;
  }

  /**
   * Deal the plan into COLUMNS columns, in plan order. Dealt like this, the
   * plan's next package is always on top of its column, because everything
   * above it comes earlier in the plan. Then `pulls` packages that are needed
   * much later are moved up near the top of a column. Those block their
   * column until they're parked in a slot.
   */
  function dealColumns(planLength, diff, rng) {
    const cols = [];
    for (let b = 0; b < COLUMNS; b++) cols.push([]);
    for (let p = 0; p < planLength; p++) {
      // Mostly deal to the shortest column (round-robin keeps the 4 tops
      // close to the plan's next packages). With probability `spread`, deal
      // to a random column instead, which scatters the order across columns.
      let b = 0;
      for (let i = 1; i < COLUMNS; i++) if (cols[i].length < cols[b].length) b = i;
      if (rng() < diff.spread) b = Rand.int(rng, 0, COLUMNS - 1);
      cols[b].push(p);
    }
    for (let t = 0; t < diff.pulls; t++) {
      const a = Rand.int(rng, 0, COLUMNS - 1);
      if (cols[a].length < 2) continue;
      const from = Rand.int(rng, Math.floor(cols[a].length * 0.3), cols[a].length - 1);
      const [p] = cols[a].splice(from, 1);
      const b = Rand.int(rng, 0, COLUMNS - 1);
      const to = Math.max(0, Math.min(cols[b].length, from - Rand.int(rng, diff.pullDist[0], diff.pullDist[1])));
      cols[b].splice(to, 0, p);
    }
    return cols;
  }

  /** The solution rule: the column top that comes earliest in the plan. */
  function solutionPick(queue, s) {
    let best = -1;
    for (const k of Rules.visible(s)) if (best < 0 || queue[k].plan < queue[best].plan) best = k;
    return best;
  }

  /**
   * Play the level with the solution strategy: let the slots eat, and
   * whenever nothing can eat, place the column top that comes earliest in the
   * plan. Returns true on a win.
   */
  function solveLevel(colours, queue, columns, slotCount = SLOT_COUNT) {
    return !!solveStats(colours, queue, columns, slotCount);
  }

  /**
   * Like solveLevel, but on a win also reports how hard the solution leans on
   * the slots: `peak` = most slots in use at once, `idle` = average number of
   * parked (non-eating) slots per tick. Returns null if the solution fails.
   */
  function solveStats(colours, queue, columns, slotCount = SLOT_COUNT) {
    const s = Rules.newState(queue.length, columns, slotCount);
    let peak = 0;
    let idle = 0;
    let ticks = 0;
    for (let guard = 0; guard < N * 2 + queue.length; guard++) {
      const st = Rules.status(colours, s);
      if (st !== 'playing') return st === 'won' ? { peak, idle: idle / Math.max(1, ticks) } : null;
      if (Rules.canProgress(colours, s)) {
        for (let i = 0; i < s.slots.length; i++) if (s.slots[i] && !Rules.canEat(colours, s, i)) idle++;
        ticks++;
        Rules.step(colours, s, null, null);
      } else {
        if (Rules.place(queue, s, solutionPick(queue, s)) < 0) return null;
        peak = Math.max(peak, s.slots.filter(Boolean).length);
      }
    }
    return null;
  }

  /** 6-8 distinct colours, none of them negligible. */
  function sceneOk(px) {
    const counts = new Array(PALETTE.length).fill(0);
    for (let i = 0; i < N; i++) counts[px[i]]++;
    const used = counts.filter((n) => n > 0);
    return used.length >= 6 && used.length <= 8 && Math.min.apply(null, used) >= 6 * AREA;
  }

  function generateLevel(seed, diffKey, size = 32) {
    setBoardSize(size);
    // Same number of packages at either size: package sizes scale with area.
    const base = DIFFICULTIES[diffKey];
    const diff = Object.assign({}, base, {
      minPkg: Math.round(base.minPkg * AREA),
      maxPkg: Math.round(base.maxPkg * AREA),
    });
    const slotCount = diff.slots || SLOT_COUNT;
    const [lo, hi] = diff.peak;
    let fallback = null; // closest miss, used only if no picture hits the target
    for (let attempt = 0; attempt < 50; attempt++) {
      const s = (seed + Math.imul(attempt, 0x9e3779b1)) >>> 0;
      const rng = mulberry32(s);
      const scene = paintScene(rng);
      if (!sceneOk(scene.pixels)) continue;
      const colours = scene.pixels;

      // Deal several times and keep the solvable deal whose solution's slot
      // use is closest to the difficulty's `peak` range. When the range
      // reaches the slot count, prefer deals with more parking.
      const plan = planPackages(colours, diff, rng);
      let best = null;
      for (let tryQ = 0; tryQ < 30; tryQ++) {
        // Ease off the pulls gradually if a picture keeps producing unsolvable columns.
        const d = tryQ < 10 ? diff : Object.assign({}, diff, { pulls: Math.round(diff.pulls * (1 - (tryQ - 9) / 21)) });
        const planCols = dealColumns(plan.length, d, rng);
        const queue = [];
        const columns = planCols.map((col, b) =>
          col.map((p) => {
            queue.push({ c: plan[p].c, n: plan[p].n, plan: p, col: b });
            return queue.length - 1;
          })
        );
        const st = solveStats(colours, queue, columns, slotCount);
        if (!st) continue;
        const off = st.peak < lo ? lo - st.peak : st.peak > hi ? st.peak - hi : 0;
        const score = off * 10 + (hi >= slotCount ? 1 - st.idle : 0);
        if (!best || score < best.score) best = { score, off, queue, columns };
        if (off === 0 && (hi < slotCount || tryQ >= 12)) break;
      }
      if (!best) continue;

      // Colour legend ordered top-to-bottom by average height (sky first).
      const sumY = new Array(PALETTE.length).fill(0);
      const cnt = new Array(PALETTE.length).fill(0);
      for (let p = 0; p < N; p++) {
        sumY[colours[p]] += Math.floor(p / W);
        cnt[colours[p]]++;
      }
      const colourList = [];
      for (let c = 0; c < PALETTE.length; c++) if (cnt[c]) colourList.push(c);
      colourList.sort((a, b) => sumY[a] / cnt[a] - sumY[b] / cnt[b]);

      const level = {
        seed: seed >>> 0,
        theme: scene.theme,
        diffKey,
        size,
        colours,
        colourList,
        slots: slotCount,
        queue: best.queue,
        columns: best.columns,
      };
      if (best.off === 0) return level;
      if (!fallback || best.score < fallback.score) fallback = { score: best.score, level };
    }
    return fallback ? fallback.level : null;
  }

  // ===========================================================================
  // 6. GAME STATE
  // ===========================================================================

  class Game {
    constructor(level) {
      setBoardSize(level.size || 32);
      this.level = level;
      this.colours = level.colours;
      this.queue = level.queue;
      this.restart();
    }

    restart() {
      this.state = Rules.newState(this.queue.length, this.level.columns, this.level.slots);
      this.status = 'playing';
    }

    get remaining() {
      return Board.remaining(this.state.bottom);
    }

    visible() {
      return Rules.visible(this.state);
    }

    canPlace(k) {
      return this.status === 'playing' && Rules.canPlace(this.state, k);
    }

    canEat(i) {
      return Rules.canEat(this.colours, this.state, i);
    }

    canProgress() {
      return Rules.canProgress(this.colours, this.state);
    }

    place(k) {
      if (!this.canPlace(k)) return -1;
      const i = Rules.place(this.queue, this.state, k);
      this.refreshStatus();
      return i;
    }

    /** One eating tick. Returns { removed, finished } or null if not playing. */
    step() {
      if (this.status !== 'playing') return null;
      const removed = [];
      const finished = [];
      Rules.step(this.colours, this.state, removed, finished);
      this.refreshStatus();
      return { removed, finished };
    }


    refreshStatus() {
      this.status = Rules.status(this.colours, this.state);
    }

    /** Pixels a package (or a slot) would eat if nothing else changed. */
    preview(c, n) {
      const out = [];
      Board.reach(this.colours, this.state.bottom, c, n, out);
      return out;
    }

  }

  // ===========================================================================
  // 6b. SCORING: MOMENTUM
  //
  // Momentum (0..1) measures how busy the slots are. It follows the share of
  // slots that are eating (all four eating = 1), rising quickly and falling
  // slowly, so a short gap between packages costs little but a slot left
  // empty drains it. Placing a package that starts eating soon after its slot
  // came free adds a boost (bigger the quicker the refill) that fades over a
  // few seconds. So several small packages swapped in quickly beat one big
  // package. The boost is capped below one slot's worth, so a full meter
  // needs all four slots eating.
  //
  // Points per second = POINTS_RATE x momentum x speed^2 x difficulty bonus.
  // One factor of speed is the faster eating; the second makes up for the
  // game finishing sooner, so a whole game at 2x is worth about twice 1x.
  // All times are real seconds.
  // ===========================================================================

  const MOMENTUM = {
    rise: 0.5, // time constant while momentum climbs towards its target
    fall: 2.0, // ... and while it drops
    kick: 0.15, // boost for an instant refill
    quick: 2.0, // refills slower than this get no boost
    boostMax: 0.2, // < 1/4, so three slots plus boost never fill the meter
    boostFade: 8.0, // time constant of the boost fading
  };
  const POINTS_RATE = 100;
  const DIFF_BONUS = { easy: 1, normal: 1.5, hard: 2.5 };

  class Momentum {
    constructor(slotCount) {
      this.slotCount = slotCount;
      this.level = 0; // smoothed share of eating slots
      this.boost = 0; // quick-refill bonus
      this.peak = 0; // meter peak marker (display only)
      this.score = 0;
      this.freeAt = new Array(slotCount).fill(0); // when each slot last came free
    }

    get value() {
      return Math.min(1, this.level + this.boost);
    }

    /** Points per second at full momentum. */
    static multiplier(speed, diffKey) {
      return POINTS_RATE * speed * speed * (DIFF_BONUS[diffKey] || 1);
    }

    /** Advance by dt seconds with `eating` slots eating; adds the points. */
    update(dt, eating, mult) {
      const target = eating / this.slotCount;
      const tau = target > this.level ? MOMENTUM.rise : MOMENTUM.fall;
      this.level += (target - this.level) * (1 - Math.exp(-dt / tau));
      this.boost *= Math.exp(-dt / MOMENTUM.boostFade);
      const v = this.value;
      this.score += v * mult * dt;
      this.peak = Math.max(v, this.peak - 0.25 * dt);
    }

    slotFreed(i, now) {
      this.freeAt[i] = now;
    }

    /** A package went into slot i at time `now`; `eats` = it started eating. */
    placed(i, now, eats) {
      if (!eats) return;
      const gap = now - this.freeAt[i];
      const k = MOMENTUM.kick * Math.max(0, 1 - gap / MOMENTUM.quick);
      this.boost = Math.min(MOMENTUM.boostMax, this.boost + k);
    }
  }

  // ===========================================================================
  // 7. RENDERER
  // ===========================================================================

  // Plain background where pixels have been eaten.
  const BG = '#000000';
  const FADE_FRAMES = 12;

  class Renderer {
    constructor(canvas, shakeEl) {
      this.canvas = canvas;
      this.shakeEl = shakeEl;
      this.ctx = canvas.getContext('2d');
      this.board = document.createElement('canvas');
      this.bctx = this.board.getContext('2d');
      this.resize();
      this.reducedMotion =
        typeof matchMedia === 'function' && matchMedia('(prefers-reduced-motion: reduce)').matches;
      this.reset();
    }

    /** Match the canvases to the current board size (32 or 64). */
    resize() {
      if (this.canvas.width === W && this.board.width === W) return;
      this.canvas.width = this.board.width = W;
      this.canvas.height = this.board.height = H;
    }

    reset() {
      this.resize();
      this.fades = [];
      this.particles = [];
      this.preview = null;
      this.shake = 0;
      this.t = 0;
    }

    /** Redraw the static board cache from game state. */
    drawBoard(game) {
      const b = this.bctx;
      const cols = game.colours;
      const bottom = game.state.bottom;
      b.fillStyle = BG;
      b.fillRect(0, 0, W, H);
      for (let x = 0; x < W; x++) {
        let y = 0;
        while (y <= bottom[x]) {
          const c = cols[y * W + x];
          let y2 = y + 1;
          while (y2 <= bottom[x] && cols[y2 * W + x] === c) y2++;
          b.fillStyle = PALETTE[c].hex;
          b.fillRect(x, y, 1, y2 - y);
          y = y2;
        }
      }
    }

    /** Pixels just eaten: each flashes white and fades out, with a particle pop. */
    addPixels(indices, colours) {
      const PX = W / 64; // particle motion was tuned for a 64px board
      for (const idx of indices) {
        const x = idx % W;
        const y = (idx / W) | 0;
        const hex = PALETTE[colours[idx]].hex;
        this.fades.push({ x, y, hex, age: 0 });
        if (!this.reducedMotion && Math.random() < 0.6 && this.particles.length < 400) {
          this.particles.push({
            x: x + 0.5,
            y: y + 0.5,
            vx: (Math.random() - 0.5) * 0.8 * PX,
            vy: (-Math.random() * 1.0 - 0.2) * PX,
            life: 16 + Math.random() * 14,
            hex,
          });
        }
      }
    }

    /** Small screen shake, e.g. when a package finishes. */
    bump(amount) {
      if (!this.reducedMotion) this.shake = Math.max(this.shake, amount);
    }

    setPreview(indices) {
      this.preview = indices && indices.length ? indices : null;
    }

    tick() {
      this.t++;
      const ctx = this.ctx;
      ctx.drawImage(this.board, 0, 0);

      // Fading pixels (already gone from the board cache).
      const alive = [];
      for (const f of this.fades) {
        f.age++;
        if (f.age > FADE_FRAMES) continue;
        alive.push(f);
        const t = f.age / FADE_FRAMES;
        ctx.globalAlpha = 1 - t;
        ctx.fillStyle = t < 0.3 ? '#ffffff' : f.hex;
        ctx.fillRect(f.x, f.y, 1, 1);
      }
      this.fades = alive;
      ctx.globalAlpha = 1;

      // Hover preview: pulse the pixels that would be eaten.
      if (this.preview) {
        const a = 0.35 + 0.25 * Math.sin(this.t * 0.18);
        ctx.fillStyle = 'rgba(255,255,255,' + a.toFixed(3) + ')';
        for (const idx of this.preview) ctx.fillRect(idx % W, (idx / W) | 0, 1, 1);
      }

      // Particles.
      const live = [];
      for (const p of this.particles) {
        p.vy += 0.06 * (W / 64);
        p.x += p.vx;
        p.y += p.vy;
        p.life--;
        if (p.life <= 0 || p.y > H + 2) continue;
        live.push(p);
        ctx.globalAlpha = Math.min(1, p.life / 10);
        ctx.fillStyle = p.hex;
        ctx.fillRect(Math.floor(p.x), Math.floor(p.y), 1, 1);
      }
      this.particles = live;
      ctx.globalAlpha = 1;

      // Screen shake (CSS transform on the frame, in screen pixels).
      if (this.shake > 0.3) {
        const dx = Math.round((Math.random() * 2 - 1) * this.shake);
        const dy = Math.round((Math.random() * 2 - 1) * this.shake);
        this.shakeEl.style.transform = 'translate(' + dx + 'px,' + dy + 'px)';
        this.shake *= 0.82;
      } else if (this.shake !== 0) {
        this.shake = 0;
        this.shakeEl.style.transform = '';
      }
    }
  }

  // ===========================================================================
  // 8. PANEL (DOM)
  // ===========================================================================

  function el(tag, cls, html) {
    const e = document.createElement(tag);
    if (cls) e.className = cls;
    if (html) e.innerHTML = html;
    return e;
  }

  const LONG_PRESS_MS = 300;

  /**
   * Preview on hover with a mouse, or on press-and-hold with touch/pen.
   * A long-press shows the preview until the finger lifts, and it doesn't
   * also count as a tap, so holding a package never places it by accident.
   * `onTap` (optional) runs on a normal click/tap.
   */
  function bindPreview(node, target, hover, onTap) {
    let timer = 0;
    let longPressed = false;
    const clear = () => {
      clearTimeout(timer);
      timer = 0;
    };
    node.addEventListener('pointerenter', (e) => {
      if (e.pointerType === 'mouse') hover(target);
    });
    node.addEventListener('pointerleave', (e) => {
      clear();
      if (e.pointerType === 'mouse' || longPressed) hover(null);
    });
    node.addEventListener('pointerdown', (e) => {
      if (e.pointerType === 'mouse') return;
      longPressed = false;
      clear();
      timer = setTimeout(() => {
        longPressed = true;
        hover(target);
      }, LONG_PRESS_MS);
    });
    const release = (e) => {
      if (e.pointerType === 'mouse') return;
      clear();
      if (longPressed) hover(null);
    };
    node.addEventListener('pointerup', release);
    node.addEventListener('pointercancel', release);
    node.addEventListener('contextmenu', (e) => e.preventDefault());
    if (onTap) {
      node.addEventListener('click', (e) => {
        if (longPressed) {
          longPressed = false;
          e.preventDefault();
          return;
        }
        onTap();
      });
    }
  }


  class Panel {
    constructor(els, handlers) {
      this.els = els;
      this.h = handlers;
      this.slotEls = [];
      this.pkgEls = new Map(); // queue index -> elements (visible packages only)
      this.legendEls = new Map();
      this.buildSlots();
    }

    buildSlots() {
      this.els.slots.innerHTML = '';
      for (let i = 0; i < SLOT_COUNT; i++) {
        const d = el(
          'div',
          'slot empty',
          '<div class="slot-top"><span class="sw"></span><span class="cnt"></span></div>' +
            '<div class="bar"><span class="fill"></span></div>' +
            '<div class="sub"></div>'
        );
        bindPreview(d, { slot: i }, this.h.hover, null);
        this.els.slots.appendChild(d);
        this.slotEls.push({
          root: d,
          sw: d.querySelector('.sw'),
          cnt: d.querySelector('.cnt'),
          fill: d.querySelector('.fill'),
          sub: d.querySelector('.sub'),
        });
      }
    }

    /** Rebuild the queue row; only needed when the set of packages changes. */
    /**
     * Rebuild the package columns (one under each slot): the placeable top
     * package, then the next UPCOMING packages greyed out, then a count of
     * the rest. Only needed when the set of packages changes.
     */
    buildQueue(game) {
      const q = this.els.queue;
      q.innerHTML = '';
      this.pkgEls.clear();
      const s = game.state;
      for (let col = 0; col < COLUMNS; col++) {
        const colEl = el('div', 'col');
        const list = game.level.columns[col];
        const pos = Rules.topPos(s, col);
        if (pos >= list.length) {
          colEl.appendChild(el('div', 'colempty', 'empty'));
        } else {
          const k = list[pos];
          const p = game.queue[k];
          const b = el(
            'button',
            'pkg',
            '<span class="key">' + (col + 1) + '</span>' +
              '<span class="sw"></span>' +
              '<span class="pinfo"><span class="pn">×' + p.n + '</span>' +
              '<span class="name">' + PALETTE[p.c].name + '</span>' +
              '<span class="sub"></span></span>'
          );
          b.type = 'button';
          b.querySelector('.sw').style.background = PALETTE[p.c].hex;
          bindPreview(b, { pkg: k }, this.h.hover, () => this.h.place(k));
          colEl.appendChild(b);
          this.pkgEls.set(k, { root: b, sub: b.querySelector('.sub') });

          for (let j = pos + 1; j <= pos + UPCOMING && j < list.length; j++) {
            const u = game.queue[list[j]];
            const d = el(
              'div',
              'pkg upcoming',
              '<span class="sw"></span><span class="pn">×' + u.n + '</span>'
            );
            d.querySelector('.sw').style.background = PALETTE[u.c].hex;
            d.title = PALETTE[u.c].name + ' ×' + u.n;
            colEl.appendChild(d);
          }
          const rest = list.length - (pos + 1 + UPCOMING);
          if (rest > 0) colEl.appendChild(el('div', 'more', '+' + rest + ' more'));
        }
        q.appendChild(colEl);
      }
    }

    buildLegend(game) {
      this.els.legend.innerHTML = '';
      this.legendEls.clear();
      for (const c of game.level.colourList) {
        const row = el(
          'div',
          'lg',
          '<span class="sw"></span><span class="name">' + PALETTE[c].name + '</span><span class="cnt"></span>'
        );
        row.querySelector('.sw').style.background = PALETTE[c].hex;
        this.els.legend.appendChild(row);
        this.legendEls.set(c, { root: row, cnt: row.querySelector('.cnt') });
      }
    }

    /**
     * `hints`: show how many pixels of each package's colour are exposed.
     * `paused`: packages can't be placed while the game is paused.
     */
    update(game, hints, paused) {
      const s = game.state;
      const cols = game.colours;
      const exposed = Board.exposedCounts(cols, s.bottom);
      const remain = Board.remainingCounts(cols, s.bottom);

      s.slots.forEach((sl, i) => {
        const e = this.slotEls[i];
        if (!sl) {
          e.root.className = 'slot empty';
          e.sw.style.background = '';
          e.cnt.textContent = '';
          e.fill.style.width = '0%';
          e.sub.textContent = 'empty';
          return;
        }
        const eating = exposed[sl.c] > 0;
        e.root.className = 'slot ' + (eating ? 'eating' : 'waiting');
        e.sw.style.background = PALETTE[sl.c].hex;
        e.cnt.textContent = sl.left;
        e.fill.style.width = ((sl.left / sl.total) * 100).toFixed(1) + '%';
        e.fill.style.background = PALETTE[sl.c].hex;
        e.sub.textContent = eating ? PALETTE[sl.c].name + ' · eating' : PALETTE[sl.c].name + ' · waiting';
      });

      for (const [k, e] of this.pkgEls) {
        const c = game.queue[k].c;
        const isExposed = exposed[c] > 0;
        e.root.className = 'pkg' + (hints ? (isExposed ? ' exposed' : ' buried') : '');
        e.root.disabled = paused || !game.canPlace(k);
        e.sub.textContent = hints ? (isExposed ? exposed[c] + ' exposed' : 'not exposed') : '';
      }

      for (const [c, e] of this.legendEls) {
        e.cnt.textContent = remain[c];
        e.root.className = 'lg' + (remain[c] === 0 ? ' done' : exposed[c] > 0 ? ' exposed' : '');
      }

      const left = game.remaining;
      this.els.left.textContent = left;
      this.els.leftBar.style.width = ((left / N) * 100).toFixed(1) + '%';
      this.els.placed.textContent = s.placedCount + '/' + game.queue.length;
    }

    setTime(sec) {
      const t = Math.floor(sec);
      const txt = Math.floor(t / 60) + ':' + String(t % 60).padStart(2, '0');
      if (this.els.time.textContent !== txt) this.els.time.textContent = txt;
    }
  }

  // ===========================================================================
  // 9. APP BOOTSTRAP, GAME LOOP & INPUT
  // ===========================================================================

  function fmtScore(n) {
    return Math.floor(n).toLocaleString('en-US');
  }

  function fmtTime(sec) {
    const t = Math.floor(sec);
    return Math.floor(t / 60) + ':' + String(t % 60).padStart(2, '0');
  }

  const App = {
    init() {
      const $ = (id) => document.getElementById(id);
      this.els = {
        canvas: $('board'),
        frame: $('frame'),
        slots: $('slots'),
        queue: $('queue'),
        legend: $('legend'),
        left: $('left'),
        leftBar: $('leftBar'),
        score: $('score'),
        rate: $('rate'),
        best: $('best'),
        mom: $('mom'),
        momFill: $('momFill'),
        momPeak: $('momPeak'),
        placed: $('placed'),
        time: $('time'),
        info: $('info'),
        msg: $('msg'),
        hints: $('hintBtn'),
        pause: $('pauseBtn'),
        restart: $('restartBtn'),
        newImg: $('newBtn'),
        diff: $('diff'),
        speed: $('speed'),
        size: $('size'),
        overlay: $('overlay'),
        ovTitle: $('ovTitle'),
        ovText: $('ovText'),
        ovA: $('ovA'),
        ovB: $('ovB'),
      };
      this.renderer = new Renderer(this.els.canvas, this.els.frame);
      this.panel = new Panel(this.els, {
        place: (k) => this.place(k),
        hover: (h) => this.setHover(h),
      });

      this.els.hints.addEventListener('click', () => this.toggleHints());
      this.els.pause.addEventListener('click', () => this.togglePause());
      this.els.restart.addEventListener('click', () => this.restart());
      this.els.newImg.addEventListener('click', () => this.newLevel(randomSeed()));
      this.els.diff.addEventListener('change', () => {
        this.diffKey = this.els.diff.value;
        this.newLevel(randomSeed());
      });
      this.els.speed.addEventListener('change', () => (this.speed = Number(this.els.speed.value)));
      this.els.size.addEventListener('change', () => {
        this.size = Number(this.els.size.value);
        try {
          localStorage.setItem('cd-size', String(this.size));
        } catch (e) {
          /* storage blocked, ignore */
        }
        this.newLevel(randomSeed());
      });
      this.els.ovA.addEventListener('click', () => this.overlayAction('a'));
      this.els.ovB.addEventListener('click', () => this.overlayAction('b'));
      document.addEventListener('keydown', (e) => this.onKey(e));
      // Switching away from the app (or locking the phone) pauses the game.
      document.addEventListener('visibilitychange', () => {
        if (document.hidden && this.game && this.game.status === 'playing' && !this.paused) this.togglePause();
      });

      this.speed = Number(this.els.speed.value) || 1;
      // Hints (exposed counts + hover preview) start off; the choice is
      // remembered on this device.
      try {
        this.hints = localStorage.getItem('cd-hints') === '1';
      } catch (e) {
        this.hints = false;
      }
      this.showHintsState();
      // Shareable URL: #<seed>-<difficulty>[-64]. Without one, use the last
      // image size chosen on this device.
      const m = /^#(\d+)-(easy|normal|hard)(?:-(32|64))?$/.exec(location.hash);
      this.diffKey = m ? m[2] : 'normal';
      this.els.diff.value = this.diffKey;
      let size = m && m[3] ? Number(m[3]) : 32; // links without a size are 32x32
      if (!m) {
        try {
          size = Number(localStorage.getItem('cd-size')) || 32;
        } catch (e) {
          /* storage blocked, keep 32 */
        }
      }
      this.size = SIZES.indexOf(size) >= 0 ? size : 32;
      this.els.size.value = String(this.size);
      this.newLevel(m ? Number(m[1]) : randomSeed());

      const loop = (t) => {
        this.frame(t);
        requestAnimationFrame(loop);
      };
      requestAnimationFrame(loop);
    },

    resetRun() {
      this.elapsed = 0;
      this.acc = 0;
      this.paused = false;
      this.hover = null;
      this.renderer.reset();
      this.mom = new Momentum(this.game.state.slots.length);
      this.recorded = false; // best score saved for this win
      this.els.best.textContent = fmtScore(this.loadBest());
      this.drawMomentum();
    },

    /** Best score on this device, per image size. */
    loadBest() {
      try {
        return Number(localStorage.getItem('cd-best-' + this.game.level.size)) || 0;
      } catch (e) {
        return 0;
      }
    },

    saveBest(score) {
      try {
        localStorage.setItem('cd-best-' + this.game.level.size, String(Math.floor(score)));
      } catch (e) {
        /* storage blocked, ignore */
      }
    },

    /** On a win: save a new best score (once). Returns a note for the overlay. */
    recordWin() {
      if (!this.recorded) {
        this.recorded = true;
        this.winNote = '';
        if (Math.floor(this.mom.score) > this.loadBest()) {
          this.saveBest(this.mom.score);
          this.els.best.textContent = fmtScore(this.mom.score);
          this.winNote = ' (new best!)';
        }
      }
      return this.winNote;
    },

    /** Momentum meter, score and current points per second. */
    drawMomentum() {
      const m = this.mom;
      const v = m.value;
      const e = this.els;
      e.momFill.style.clipPath = 'inset(' + ((1 - v) * 100).toFixed(1) + '% 0 0 0)';
      e.momPeak.style.bottom = 'calc(' + (m.peak * 100).toFixed(1) + '% - 2px)';
      e.mom.classList.toggle('full', v > 0.98);
      const pct = String(Math.round(v * 100));
      if (e.mom.getAttribute('aria-valuenow') !== pct) e.mom.setAttribute('aria-valuenow', pct);
      const sc = fmtScore(m.score);
      if (e.score.textContent !== sc) e.score.textContent = sc;
      const playing = this.game.status === 'playing' && !this.paused;
      const rate = playing ? String(Math.round(v * Momentum.multiplier(this.speed, this.game.level.diffKey))) : '0';
      if (e.rate.textContent !== rate) e.rate.textContent = rate;
    },

    newLevel(seed) {
      let level = null;
      for (let k = 0; !level && k < 20; k++) level = generateLevel(seed + k * 7777, this.diffKey, this.size);
      if (!level) {
        this.els.msg.textContent = 'Could not generate an image, try again.';
        return;
      }
      this.game = new Game(level);
      this.resetRun();
      this.panel.buildLegend(this.game);
      this.panel.buildQueue(this.game);
      this.els.info.textContent =
        level.theme + ' · ' + level.size + '×' + level.size + ' · #' + level.seed + ' · ' + DIFFICULTIES[level.diffKey].label +
        ' · ' + level.queue.length + ' packages';
      try {
        history.replaceState(null, '', '#' + level.seed + '-' + level.diffKey + (level.size === 64 ? '-64' : ''));
      } catch (e) {
        /* file:// or sandboxed, ignore */
      }
      this.sync('New image. Put a package in a slot: it eats its colour from the bottom up.');
    },

    restart() {
      this.game.restart();
      this.resetRun();
      this.panel.buildQueue(this.game);
      this.sync('Restarted.');
    },

    place(k) {
      if (this.paused) return; // no placing while paused
      const p = this.game.queue[k];
      const i = this.game.place(k);
      if (i < 0) return;
      this.mom.placed(i, this.elapsed, this.game.canEat(i));
      this.hover = null;
      this.panel.buildQueue(this.game);
      this.sync(
        PALETTE[p.c].name + ' ×' + p.n + ' → slot ' + (i + 1) +
          (this.game.canEat(i) ? '.' : '. Nothing to eat yet: it waits until ' + PALETTE[p.c].name + ' is exposed.')
      );
    },

    /** Hints toggle: exposed counts under packages + hover preview. */
    toggleHints() {
      this.hints = !this.hints;
      try {
        localStorage.setItem('cd-hints', this.hints ? '1' : '0');
      } catch (e) {
        /* storage blocked: the toggle still works for this session */
      }
      this.showHintsState();
      this.sync(
        this.hints
          ? 'Hints on: exposed counts are shown, and hovering (or holding) a package highlights what it would eat.'
          : 'Hints off.'
      );
    },

    showHintsState() {
      this.els.hints.textContent = this.hints ? 'Hints: on (X)' : 'Hints: off (X)';
      this.els.hints.setAttribute('aria-pressed', String(this.hints));
      this.els.hints.classList.toggle('on', this.hints);
    },

    togglePause() {
      if (this.game.status !== 'playing') return;
      this.paused = !this.paused;
      this.els.pause.textContent = this.paused ? 'Resume (P)' : 'Pause (P)';
      this.sync(this.paused ? 'Paused.' : 'Resumed.');
    },

    setHover(h) {
      this.hover = h;
      this.updatePreview();
    },

    updatePreview() {
      const g = this.game;
      let px = null;
      if (this.hints && this.hover && g.status === 'playing') {
        if (this.hover.slot !== undefined) {
          const sl = g.state.slots[this.hover.slot];
          if (sl) px = g.preview(sl.c, sl.left);
        } else {
          const p = g.queue[this.hover.pkg];
          px = g.preview(p.c, p.n);
        }
      }
      this.renderer.setPreview(px);
    },

    /** Real-time loop: slots eat EAT_RATE pixels per second each. */
    frame(t) {
      const dt = this.last ? Math.min(0.1, (t - this.last) / 1000) : 0;
      this.last = t;
      const g = this.game;
      if (g && g.status === 'playing' && !this.paused) {
        this.elapsed += dt;
        this.panel.setTime(this.elapsed);
        let eating = 0;
        for (let i = 0; i < g.state.slots.length; i++) if (g.canEat(i)) eating++;
        this.mom.update(dt, eating, Momentum.multiplier(this.speed, g.level.diffKey));
        if (g.canProgress()) {
          this.acc += dt * EAT_RATE * (W / 64) * this.speed;
          let changed = false;
          let msg = null;
          for (let n = 0; this.acc >= 1 && n < 16; n++) {
            this.acc -= 1;
            const r = g.step();
            if (!r || !r.removed.length) {
              this.acc = 0;
              break;
            }
            changed = true;
            this.renderer.addPixels(r.removed, g.colours);
            if (r.finished.length) {
              for (const i of r.finished) this.mom.slotFreed(i, this.elapsed);
              this.renderer.bump(3);
              msg = 'Slot ' + r.finished.map((i) => i + 1).join(' & ') + ' finished and is free.';
            }
            if (g.status !== 'playing') break;
          }
          if (changed) this.sync(msg);
        } else {
          this.acc = 0;
        }
      }
      if (g && this.mom) this.drawMomentum();
      this.renderer.tick();
    },

    sync(msg) {
      const g = this.game;
      this.renderer.drawBoard(g);
      this.updatePreview();
      this.panel.update(g, this.hints, this.paused);
      this.panel.setTime(this.elapsed);
      if (msg) this.els.msg.textContent = msg;

      const ov = this.els.overlay;
      if (g.status === 'won') {
        this.els.ovTitle.textContent = 'Image decomposed!';
        this.els.ovText.textContent =
          'Score ' + fmtScore(this.mom.score) + this.recordWin() +
          '. Cleared in ' + fmtTime(this.elapsed) + ' with ' + g.queue.length + ' packages.';
        this.els.ovA.textContent = 'New image';
        this.els.ovB.textContent = 'Replay';
        ov.dataset.kind = 'won';
        ov.hidden = false;
      } else if (g.status === 'lost') {
        this.els.ovTitle.textContent = 'Stuck!';
        this.els.ovText.textContent =
          'All four slots are waiting for colours that aren\'t exposed. ' + g.remaining + ' px left. Score so far ' +
          fmtScore(this.mom.score) + '.';
        this.els.ovA.textContent = 'Restart';
        this.els.ovB.textContent = 'New image';
        ov.dataset.kind = 'lost';
        ov.hidden = false;
      } else if (this.paused) {
        this.els.ovTitle.textContent = 'Paused';
        this.els.ovText.textContent = 'The slots stop eating, and no packages can be placed, while paused.';
        this.els.ovA.textContent = 'Resume';
        this.els.ovB.textContent = 'Restart';
        ov.dataset.kind = 'paused';
        ov.hidden = false;
      } else {
        ov.hidden = true;
      }
      if (!this.paused) this.els.pause.textContent = 'Pause (P)';
    },

    overlayAction(which) {
      const kind = this.els.overlay.dataset.kind;
      if (kind === 'won') which === 'a' ? this.newLevel(randomSeed()) : this.restart();
      else if (kind === 'paused') which === 'a' ? this.togglePause() : this.restart();
      else which === 'a' ? this.restart() : this.newLevel(randomSeed());
    },

    onKey(e) {
      if (e.metaKey || e.ctrlKey || e.altKey) return;
      if (e.target && /^(INPUT|SELECT|TEXTAREA|BUTTON)$/.test(e.target.tagName) && e.key === ' ') return;
      if (e.target && /^(INPUT|SELECT|TEXTAREA)$/.test(e.target.tagName)) return;
      const k = e.key.toUpperCase();
      if (k >= '1' && k <= String(COLUMNS)) {
        const q = Rules.top(this.game.state, Number(k) - 1);
        if (q >= 0) this.place(q);
        return;
      }
      if (k === 'X') return this.toggleHints();
      if (k === 'P' || k === ' ') {
        e.preventDefault();
        return this.togglePause();
      }
    },
  };

  function randomSeed() {
    return Math.floor(Math.random() * 1e9);
  }

  // Exports for headless testing (node); the browser just boots the app.
  const api = {
    get W() { return W; },
    get H() { return H; },
    get N() { return N; },
    Momentum, SIZES, setBoardSize, COLUMNS, SLOT_COUNT, PALETTE, DIFFICULTIES, Board, Rules, Game, Renderer, solveStats,
    generateLevel, solveLevel, solutionPick, paintScene, mulberry32,
  };
  if (typeof module !== 'undefined' && module.exports) module.exports = api;
  if (typeof document !== 'undefined') {
    // Offline support / installable app (needs HTTPS or localhost).
    if ('serviceWorker' in navigator && /^(https:|http:\/\/localhost|http:\/\/127\.)/.test(location.href)) {
      window.addEventListener('load', () => navigator.serviceWorker.register('sw.js').catch(() => {}));
    }
    if (document.readyState === 'loading') document.addEventListener('DOMContentLoaded', () => App.init());
    else App.init();
  }
})();
