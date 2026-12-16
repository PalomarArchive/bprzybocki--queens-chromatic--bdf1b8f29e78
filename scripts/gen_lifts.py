#!/usr/bin/env python3
"""Generate Lean modules for the fourfold lifts.

Usage: gen_lifts.py VERIFICATION_DIR OUT_DIR [--check] [N...]

VERIFICATION_DIR holds verify.py, construct_doubling.py and the lift records. For each order N
the modules OUT_DIR/N<N>/Base.lean (the source and the levels below the last), the parts
OUT_DIR/N<N>/P<k>.lean (the checks of the last level, a block of classes per declaration) and
OUT_DIR/N<N>.lean (the coloring) are written, and the index OUT_DIR.lean lists every order. The
orders are those of verify.py: the lift records for 2304, 3456, 4608, 5184, 5832, 6912 and 7776,
the first level of the records for 5832 (order 2916) and the column pairs for 8748. The order-8748
board is written transposed, so that its source is the formula for 2187 with the rows reversed.

The levels follow Witness/Lift.lean. Each class is rebuilt from the records in the order of
the Lean levels, and its digits are read off by matching each square of the level to the square
of the recorded class in its orbit. The classes are checked packed, 16 bits per square
(Witness/SwarLift.lean, Witness/SwarPaired.lean), with the constants of Swar/Data.lean and
Swar/Data14.lean (scripts/gen_swar.py); the spreading masks the modules need are printed last. With --check, the classes of the last level are rebuilt from
the written data as Lift.lean defines them and checked here as well. This script is not trusted:
the kernel checks its output.
"""

import gzip
import sys
from pathlib import Path

CELLS = 36864         # squares per declaration
PART_CELLS = 2000000  # squares per part module
SUBBOARDS = ((0, 0), (0, 1), (1, 0), (1, 1))
# The explicit boards rebuilt as lift chains from their projections.
RECOVERED = [768, 864, 972, 1152, 1296, 1536, 1728, 1944, 2592, 3888]


def fold(N, x):
    return min(x, N - 1 - x)


def copy(p, k, M):
    r, c = p
    return (M - 1 - r if k & 2 else r, M - 1 - c if k & 1 else c)


def kap(p, h, hh):
    return (hh * p) ^ (h * (2 if p == 1 else 1))


def match(pre, target, N):
    """The squares of `target` in the orbits of `pre`, and the row and column digits."""
    orbit = {}
    for x, y in target:
        key = (fold(N, x), fold(N, y))
        if key in orbit:
            raise ValueError("two squares of a class in one orbit")
        orbit[key] = (x, y)
    points, rows, cols = [], [], []
    for x, y in pre:
        X, Y = orbit.pop((fold(N, x), fold(N, y)))
        points.append((X, Y))
        rows.append(int(X != x))
        cols.append(int(Y != y))
    if orbit:
        raise ValueError("the levels do not match the records")
    return points, rows, cols


def word(bits):
    return sum(b << j for j, b in enumerate(bits))


def full_word(rows, cols):
    return sum((r << (2 * j + 1)) | (c << (2 * j)) for j, (r, c) in enumerate(zip(rows, cols)))


class Order:
    """The data of one order: source, labels, levels, and the digits of the last level."""


def first_level(o, labels, words):
    """Level-1 classes in Lean order from the source classes and the recorded words."""
    m = o.m
    o.labels = labels
    level, digits = [], []
    for t, (labs, w) in enumerate(zip(labels, words)):
        pre = [(4 * i + 2 * a, 4 * o.gs[o.strip(s)][labs[s]][i] + 2 * b)
               for s, (a, b) in enumerate(SUBBOARDS) for i in range(m)]
        target = o.verify.reflected_choice(pre, w, 4 * m) if isinstance(w, str) else w
        points, rows, cols = match(pre, target, 4 * m)
        level.append(points)
        digits.append((rows, cols))
    return level, digits


def parse_records(o, n):
    v = o.verify
    with gzip.open(o.vdir / f"lift_records_{n}.txt.gz", "rt", encoding="ascii") as f:
        n0, m = map(int, next(f).split())
        board = [list(map(int, next(f).split())) for _ in range(m)]
        records = [line.split() for line in f]
    steps = v.LIFT_STEPS[n0 // m]
    field_count, width = 1, 1
    for step in steps:
        field_count += width * (3 if step == "D" else 8)
        width *= 2 if step == "D" else 4
    label_count = len(records[0]) - field_count
    labels = [v.strip_labels(r[:label_count]) for r in records]
    fields = [iter(r[label_count:]) for r in records]
    return n0, m, board, steps, labels, fields


def source_of_board(o, *boards):
    """One source for all subboards, or one for each row strip."""
    m = len(boards[0])
    o.m = m
    o.gs = []
    for board in boards:
        g = [[0] * m for _ in range(m)]
        for i, row in enumerate(board):
            if sorted(row) != list(range(m)):
                raise ValueError("source row is not a permutation")
            for j, label in enumerate(row):
                g[label][i] = j
        o.gs.append(g)
    o.strip = (lambda s: s // 2) if len(boards) == 2 else (lambda s: 0)


def build_records(o, n, first_only=False):
    n0, m, board, steps, labels, fields = parse_records(o, n)
    source_of_board(o, board)
    level, digits = first_level(o, labels, [next(f) for f in fields])
    o.levels = [("1", level, digits)]
    if first_only:
        o.n = 4 * m
        return
    order = 4 * m
    owner = list(range(m))  # record of each class
    for step in steps:
        new, new_digits, data = [], [], []
        new_owner = []
        for t, points in enumerate(level):
            f = fields[owner[t]]
            copies = o.verify.reflected_copies(points, order)
            if step == "D":
                p = int(next(f))
                halves = ((0, p), tuple(k for k in (1, 2, 3) if k != p))
                data.append(p - 1)
                for h in range(2):
                    if (kap(p, h, 0), kap(p, h, 1)) != halves[h]:
                        raise ValueError("unexpected doubling halves")
                    cells = [(2 * r, 2 * c) for k in halves[h] for r, c in copies[k]]
                    target = o.verify.reflected_choice(cells, next(f), 2 * order)
                    pre = [(2 * x, 2 * y) for hh in range(2)
                           for x, y in (copy(q, kap(p, h, hh), order) for q in points)]
                    pts, rows, cols = match(pre, target, 2 * order)
                    new.append(pts)
                    new_digits.append((rows, cols))
                    new_owner.append(owner[t])
            else:
                recs = []
                for _ in range(4):
                    labs = next(f)
                    cells = o.verify.fourfold_cells(copies[int(k)] for k in labs)
                    recs.append(([int(k) for k in labs],
                                 o.verify.reflected_choice(cells, next(f), 4 * order)))
                base = recs[0][0]
                by_q = {}
                for labs, target in recs:
                    x = labs[0] ^ base[0]
                    if any(labs[s] ^ base[s] != x for s in range(4)) or x in by_q:
                        raise ValueError("lift labels are not translates")
                    by_q[x] = target
                data.append(sum(k << (2 * s) for s, k in enumerate(base)))
                for q in range(4):
                    pre = [(4 * x + 2 * a, 4 * y + 2 * b) for s, (a, b) in enumerate(SUBBOARDS)
                           for x, y in (copy(pt, base[s] ^ q, order) for pt in points)]
                    pts, rows, cols = match(pre, by_q[q], 4 * order)
                    new.append(pts)
                    new_digits.append((rows, cols))
                    new_owner.append(owner[t])
            order_next = 2 * order if step == "D" else 4 * order
        o.levels.append((step, new, new_digits, data))
        level, owner, order = new, new_owner, order_next
    o.n = order
    if o.n != n:
        raise ValueError("wrong order")


def build_column_pairs(o):
    """Order 8748, transposed: level 1 over the order-2187 formula with the rows reversed."""
    import construct_doubling as cd
    v = o.verify
    classes = v.column_pair_classes(o.vdir / "reflected_column_pairs.txt")
    n = next(classes)
    m = n // 4
    with (o.vdir / "reflected_column_pairs.txt").open(encoding="ascii") as f:
        next(f)
        pairs = [tuple(map(int, line.split())) for line in f]
    board = cd.source_rows(m, -1)
    # Orientation 1: row i of the source is row m - 1 - i of the board.
    flipped = board[::-1]
    o.nine = True  # the source is written in the form `scolK` (`nine_lines`)
    source_of_board(o, flipped)
    targets = [[(c, r) for r, c in points] for points in classes]
    labels = [(board[0][a], board[0][a], board[0][b], board[0][b]) for a, b in pairs]
    level, digits = first_level(o, labels, targets)
    o.levels = [("1", level, digits)]
    o.n = n


def board_chain(B, depth=None):
    """Project the board B while it is a fourfold lift: the levels (board, quartet ids, the four
    projections) from the top, and the sources. The first level may have one source for each
    row strip."""
    import numpy as np
    chain = []
    srcs = None
    while depth is None or len(chain) < depth:
        n = B.shape[0]
        if n % 4:
            break
        rho = np.full(n, -1, np.int64)
        rho[B] = B[::-1]
        gam = np.full(n, -1, np.int64)
        gam[B] = B[:, ::-1]
        if not ((rho[B] == B[::-1]).all() and (gam[B] == B[:, ::-1]).all()):
            break
        four = np.stack([np.arange(n), rho, gam, rho[gam]])
        if any(len(set(four[:, c].tolist())) != 4 for c in range(n)):
            break
        mins = four.min(axis=0)
        ids = {v: k for k, v in enumerate(sorted(set(mins.tolist())))}
        Q = np.array([ids[v] for v in mins.tolist()], dtype=np.int64)
        P = [Q[B[2 * a::4, 2 * b::4]] for a, b in SUBBOARDS]
        M = n // 4
        if not all(len(set(r)) == M for p in P for r in p.tolist()):
            break
        def relabel(X, Y):
            sigma = np.full(M, -1, np.int64)
            sigma[X] = Y
            return (sigma[X] == Y).all() and len(set(sigma.tolist())) == M
        if not all(relabel(P[0], P[s]) for s in range(1, 4)):
            if relabel(P[0], P[1]) and relabel(P[2], P[3]):
                chain.append((B, Q, P))
                srcs = [P[0], P[2]]
            break
        chain.append((B, Q, P))
        B = P[0]
    if not chain:
        raise ValueError("the board is not a fourfold lift")
    return chain, srcs or [B]


def positions(B):
    """The squares of each value of B, a square array whose values each occur equally often."""
    import numpy as np
    n = B.shape[0]
    flat = B.ravel()
    k = flat.size // (int(flat.max()) + 1)
    idx = np.argsort(flat, kind="stable").reshape(-1, k)
    return [list(zip((row // n).tolist(), (row % n).tolist())) for row in idx]


def build_board(o, n):
    """Recover the levels of the explicit board of order n from its projections, with as many
    fourfold steps above the first level as the board admits."""
    import numpy as np
    raw = (o.vdir / "boards" / f"n{n}_colorings.txt").read_bytes().split()
    B = np.array(raw, dtype=np.int64).reshape(n, n)
    depth = len(board_chain(B)[0])
    while True:
        try:
            return build_chain(o, n, *board_chain(B, depth))
        except ValueError:
            if depth == 1:
                raise
            depth -= 1


def build_chain(o, n, chain, srcs):
    source_of_board(o, *(x.tolist() for x in srcs))
    m = o.m
    B1, Q1, P1 = chain[-1]
    labels = [[0] * 4 for _ in range(m)]
    for s in range(4):
        for x, t in zip(P1[2 * o.strip(s)].ravel().tolist(), P1[s].ravel().tolist()):
            labels[t][s] = x
    rep = lambda Q: [min(c for c in range(len(Q)) if Q[c] == v) for v in range(len(Q) // 4)]
    reps = rep(Q1.tolist())
    pos = positions(B1)
    level, digits = first_level(o, [tuple(l) for l in labels], [pos[c] for c in reps])
    o.levels = [("1", level, digits)]
    rec = reps
    order = 4 * m
    for k in range(len(chain) - 2, -1, -1):
        Bn, Qn, Pn = chain[k]
        QM = chain[k + 1][1].tolist()
        group = {}
        for v, g in enumerate(QM):
            group.setdefault(g, []).append(v)
        pos_s = [[frozenset(x) for x in positions(p)] for p in Pn]
        reps_n = rep(Qn.tolist())
        pos_n = positions(Bn)
        new, new_digits, data, new_rec = [], [], [], []
        for t, points in enumerate(level):
            C = [frozenset(copy(pt, kk, order) for pt in points) for kk in range(4)]
            ks = {}
            for v in group[QM[rec[t]]]:
                ks[v] = [C.index(pos_s[s][v]) if pos_s[s][v] in C else -1 for s in range(4)]
            base = ks[rec[t]]
            if base[0] != 0 or -1 in base:
                raise ValueError("the projections are not copies")
            by_q = {}
            for v, kv in ks.items():
                q = kv[0]
                if any(kv[s] != base[s] ^ q for s in range(4)) or q in by_q:
                    raise ValueError("lift labels are not translates")
                by_q[q] = v
            data.append(sum(kk << (2 * s) for s, kk in enumerate(base)))
            for q in range(4):
                c = reps_n[by_q[q]]
                pre = [(4 * x + 2 * a, 4 * y + 2 * b) for s, (a, b) in enumerate(SUBBOARDS)
                       for x, y in (copy(pt, base[s] ^ q, order) for pt in points)]
                pts, rows, cols = match(pre, pos_n[c], 4 * order)
                new.append(pts)
                new_digits.append((rows, cols))
                new_rec.append(c)
        o.levels.append(("M", new, new_digits, data))
        level, rec, order = new, new_rec, 4 * order
    o.n = order
    if o.n != n:
        raise ValueError("wrong order")


def check(o):
    """Rebuild the last level from the written data as Lift.lean does and check it."""
    m = o.m
    N = o.n
    seen = bytearray((N // 2) ** 2)

    def visit(points):
        lines = [set(), set(), set(), set()]
        for x, y in points:
            for s, key in zip(lines, (x, y, x + y, x - y)):
                if key in s:
                    raise ValueError("attack")
                s.add(key)
            k = fold(N, x) * (N // 2) + fold(N, y)
            if seen[k]:
                raise ValueError("orbit used twice")
            seen[k] = 1

    rf = lambda b, M, x: M - 1 - x if b else x
    # level 1 from the source, the labels and the digits
    lv = []
    step0 = o.levels[0]
    for t in range(m):
        labs = o.labels[t]
        rows, cols = step0[2][t]
        lv.append([(rf(rows[s * m + i], 4 * m, 4 * i + 2 * a),
                    rf(cols[s * m + i], 4 * m, 4 * o.gs[o.strip(s)][labs[s]][i] + 2 * b))
                   for s, (a, b) in enumerate(SUBBOARDS) for i in range(m)])
    order = 4 * m
    for step, _, digits, data in o.levels[1:]:
        new = []
        for t, P in enumerate(lv):
            if step == "D":
                p = data[t] % 3 + 1
                for h in range(2):
                    rows, cols = digits[2 * t + h]
                    new.append([(rf(rows[hh * order + i], 2 * order, 2 * copy(P[i], kap(p, h, hh), order)[0]),
                                 rf(cols[hh * order + i], 2 * order, 2 * copy(P[i], kap(p, h, hh), order)[1]))
                                for hh in range(2) for i in range(order)])
            else:
                for q in range(4):
                    rows, cols = digits[4 * t + q]
                    new.append([(rf(rows[s * order + i], 4 * order,
                                    4 * copy(P[i], ((data[t] >> 2 * s) & 3) ^ q, order)[0] + 2 * a),
                                 rf(cols[s * order + i], 4 * order,
                                    4 * copy(P[i], ((data[t] >> 2 * s) & 3) ^ q, order)[1] + 2 * b))
                                for s, (a, b) in enumerate(SUBBOARDS) for i in range(order)])
        lv = new
        order *= 2 if step == "D" else 4
    if order != N or len(lv) != N // 4:
        raise ValueError("wrong last level")
    for P in lv:
        visit(P)
    if not all(seen):
        raise ValueError("orbits missed")


# --- Lean output -------------------------------------------------------------------------------

def hexlist(name, xs, per_line=1):
    body = ",\n".join("  " + ", ".join(f"0x{x:x}" for x in xs[i:i + per_line])
                      for i in range(0, len(xs), per_line))
    return [f"def {name} : List ℕ := [", body + "]", ""]


def declist(name, xs):
    body = ",\n".join("  " + ", ".join(map(str, xs[i:i + 20])) for i in range(0, len(xs), 20))
    return [f"def {name} : List ℕ := [", body + "]", ""]


def forall_term(names):
    term = "forall_lt_zero"
    for name in names:
        term = f"(forall_lt_succ {term} {name})"
    return term


def header(imports, doc):
    return ["module", "", *imports, "", f"/-! {doc} -/", "", "@[expose] public section", ""]


def last_kind(o):
    """The scheme of the last level: 'M' (paired), 'D' (full), '1' (full) or '1P' (paired)."""
    step = o.levels[-1][0]
    if step == "M":
        return "M"
    if step == "D":
        return "D"
    rows, cols = o.levels[0][2][0]
    m = o.m
    paired = all(
        all(rows[(2 * a + 1) * m + i] != rows[2 * a * m + i] for a in range(2) for i in range(m))
        and all(cols[s * m + i] == s // 2 for s in range(4) for i in range(m))
        for rows, cols in o.levels[0][2])
    return "1P" if paired else "1"


def last_words(o, kind):
    """The digit word of each class of the last level."""
    out = []
    digits = o.levels[-1][2]
    if kind == "M":
        M = o.n // 4
        for rows, cols in digits:
            w = 0
            for i in range(M):
                for a in range(2):
                    R = rows[2 * a * M + i]
                    if rows[(2 * a + 1) * M + i] != 1 - R:
                        raise ValueError("row digits are not paired")
                    w |= R << (4 * i + a)
                for b in range(2):
                    C = cols[b * M + i]
                    if cols[(2 + b) * M + i] != 1 - C:
                        raise ValueError("column digits are not paired")
                    w |= C << (4 * i + 2 + b)
            out.append(w)
    elif kind == "1P":
        m = o.m
        for rows, cols in digits:
            out.append(sum(rows[2 * a * m + i] << (2 * i + a) for i in range(m) for a in range(2)))
    else:
        out = [full_word(rows, cols) for rows, cols in digits]
    return out


N0 = 8192   # fields of the shared packed constants (`Swar/Data.lean`)
NINE_CC = 16  # words of the nine source per literal
SPREADS = set()  # the spreading masks `S<a>_<d>` the modules use


def dbits(x):
    """The least `d` with `x ≤ 2 ^ d`."""
    return max(1, (x - 1).bit_length())


def net_take(N):
    """The stages of the merge network that sort `N ≤ 2 ^ D` fields."""
    D = dbits(N)
    return D * (D + 1) // 2


def spread(a, d):
    SPREADS.add((a, d))
    return f"S{a}_{d}"


def pk(vals):
    return sum(v << (16 * i) for i, v in enumerate(vals))


def nine_lines(o):
    """The order-8748 source as `scolK`: the offsets `δ` in `DL` and the words `c` in `CW`."""
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    import gen_doublings as gd
    m, m1 = o.m, o.m // 3
    col = lambda k, j: o.gs[0][k][j]
    for fr in (False, True):
        try:
            delta, cw = gd.source_data(m, m1, fr, col)
            break
        except ValueError:
            pass
    else:
        raise ValueError("the source is not of the form of scolK")
    o.nine_fr = "true" if fr else "false"
    chunks = [sum(x << (2 * m * i) for i, x in enumerate(cw[a:a + NINE_CC]))
              for a in range(0, m1, NINE_CC)]
    return [f"def DL : ℕ := 0x{pk(delta):x}", "",
            *hexlist("CW", chunks),
            f"theorem DL_lt : DL < 2 ^ (16 * {m}) := by decide +kernel", "",
            f"theorem DL_ok : ∀ j, j < {m} → fw 16 DL j < {m1} := by decide +kernel", "",
            "/-- The source: label `l` lies in column `g s l i` of row `i`, in the form `scolK` "
            "with the offsets `δ` in `DL` and the words `c` in `CW`. -/",
            f"def g (_s l i : ℕ) : ℕ := scolK {m1} {o.nine_fr} (fw 16 DL) (arr CW (Nat.mul 2 {m}) {NINE_CC}) l i", "",
            f"theorem g_lt (s l i : ℕ) (_ : s < 4) (_ : l < {m}) (_ : i < {m}) : g s l i < {m} := by",
            f"  have h := scol_lt (m1 := {m1}) (by decide) {o.nine_fr} (fw 16 DL)",
            f"    (fw 2 (arr CW (Nat.mul 2 {m}) {NINE_CC} (l % {m1}))) (l % {m1}) (l / {m1}) i",
            "  unfold g scolK", "  omega", "",
            f"theorem g_inj (s i l l' : ℕ) (_ : s < 4) (_ : i < {m}) (hl : l < {m}) (hl' : l' < {m})",
            "    (h : g s l i = g s l' i) : l = l' := by",
            "  unfold g at h",
            f"  exact scolK_inj (m1 := {m1}) (by decide) _ _ _ (by omega) (by omega) h", ""]


def write(o, out_dir):
    n, m = o.n, o.m
    ns = f"QueensChromatic.Lifts.N{n}"
    d = out_dir / f"N{n}"
    d.mkdir(parents=True, exist_ok=True)
    kind = last_kind(o)
    nine = hasattr(o, "nine")
    assert kind in (("1P",) if nine else ("M", "D", "1")), kind
    steps = [lv[0] for lv in o.levels]
    dec4 = "(by decide) (by decide) (by decide) (by decide)"
    netok = "(fun s hs => NET_ok s (List.mem_of_mem_take hs))"
    # Base module.
    imports = (["public import QueensChromatic.Witness.SwarPaired",
                "public import QueensChromatic.Swar.Data14"] if nine else
               ["public import QueensChromatic.Witness.SwarLift",
                "public import QueensChromatic.Swar.Data"])
    lines = header(imports,
                   f"Generated by `scripts/gen_lifts.py`: the source and the lower levels of the "
                   f"lift of order `{n}`.")
    lines += [f"namespace {ns}", "", "open QueensChromatic.Swar", "", "set_option maxRecDepth 100000", ""]
    lt_sig = f"(s l i : ℕ) (_ : s < 4) (hl : l < {m}) (hi : i < {m}) : g s l i < {m}"
    inj_sig = (f"(s i l l' : ℕ) (_ : s < 4) (hi : i < {m}) (hl : l < {m}) (hl' : l' < {m})\n"
               "    (h : g s l i = g s l' i) : l = l'")
    bits = max(1, (m - 1).bit_length())
    chunk = max(1, min(m, 40000 // m))
    nc = -(-m // chunk)
    two = len(o.gs) == 2
    if nine:
        lines += nine_lines(o)
    for j, gj in enumerate([] if nine else o.gs):
        name, gname = (f"src{j}", f"g{j}") if two else ("src", "g0")
        cols = [sum(gj[l][i] << (bits * i) for i in range(m)) for l in range(m)]
        lines += hexlist(name, cols)
        lines += [f"theorem {name}_length : {name}.length = {m} := by decide +kernel", ""]
        for k in range(nc):
            lines += [f"theorem {name}_{k} : srcOK {bits} {m} {name} ({k} * {chunk}) "
                      f"(min {chunk} ({m} - {k} * {chunk})) = true := by",
                      "  decide +kernel", ""]
        lines += [f"theorem {gname}_rows : ∀ i, i < {m} →",
                  f"    (∀ l, l < {m} → fldw {bits} ({name}.getD l 0) i < {m}) ∧",
                  f"    ∀ l l', l < {m} → l' < {m} →",
                  f"      fldw {bits} ({name}.getD l 0) i = fldw {bits} ({name}.getD l' 0) i → l = l' :=",
                  f"  srcOK_rows {name}_length (c := {chunk}) (nb := {nc}) (by decide)",
                  f"    {forall_term([f'{name}_{k}' for k in range(nc)])}", ""]
    if two:
        lines += ["/-- The sources: label `l` of subboard `s` lies in column `g s l i` of row `i`; "
                  "the row strip `s / 2` chooses the source. -/",
                  f"def g (s l i : ℕ) : ℕ := Bool.rec (motive := fun _ => ℕ) "
                  f"(fldw {bits} (src0.getD l 0) i)",
                  f"  (fldw {bits} (src1.getD l 0) i) (Nat.ble 2 s)", "",
                  f"theorem g_lt {lt_sig} := by",
                  "  unfold g",
                  "  cases hb : Nat.ble 2 s",
                  "  · exact (g0_rows i hi).1 l hl",
                  "  · exact (g1_rows i hi).1 l hl", "",
                  f"theorem g_inj {inj_sig} := by",
                  "  unfold g at h",
                  "  cases hb : Nat.ble 2 s <;> rw [hb] at h",
                  "  · exact (g0_rows i hi).2 l l' hl hl' h",
                  "  · exact (g1_rows i hi).2 l l' hl hl' h", ""]
    elif not nine:
        lines += ["/-- The source: label `l` lies in column `g s l i` of row `i`. -/",
                  f"def g (_s l i : ℕ) : ℕ := fldw {bits} (src.getD l 0) i", "",
                  f"theorem g_lt {lt_sig} :=", "  (g0_rows i hi).1 l hl", "",
                  f"theorem g_inj {inj_sig} :=", "  (g0_rows i hi).2 l l' hl hl' h", ""]
    labs = [sum(l << (16 * s) for s, l in enumerate(ls)) for ls in o.labels]
    lines += hexlist("labs", labs, 8)
    lines += [f"theorem labs_length : labs.length = {m} := by decide +kernel", "",
              "/-- Label `L t s` of slot `s` of record `t`. -/",
              "def L (t s : ℕ) : ℕ := fldw 16 (labs.getD t 0) s", ""]
    for s4 in range(4):
        lines += [f"theorem lane{s4} : lowDistinctBy (fun w => fldw 16 w {s4}) {m} labs 0 = true := by",
                  "  decide +kernel", ""]
    lines += [f"theorem lanes : ∀ s, s < 4 → lowDistinctBy (fun w => fldw 16 w s) {m} labs 0 = true :=",
              f"  {forall_term([f'lane{s4}' for s4 in range(4)])}", "",
              f"theorem L_lt (t s : ℕ) (ht : t < {m}) (hs : s < 4) : L t s < {m} :=",
              f"  (lowDistinctBy_spec (lanes s hs)).1 t (by rw [labs_length]; exact ht)", "",
              f"theorem L_inj (s t t' : ℕ) (hs : s < 4) (ht : t < {m}) (ht' : t' < {m})",
              "    (h : L t s = L t' s) : t = t' :=",
              "  (lowDistinctBy_spec (lanes s hs)).2 t t' (by rw [labs_length]; exact ht)",
              "    (by rw [labs_length]; exact ht') h", ""]
    # The packed first level.
    d1, ds = dbits(4 * m), dbits(m)
    if nine:
        S1, Ss = None, spread(2, ds)
    else:
        S1, Ss = spread(2, d1), spread(bits, ds)
    R0 = pk([4 * (j % m) + 2 * (j // m // 2) for j in range(4 * m)])
    OFF = pk([2 * (j // m % 2) for j in range(4 * m)])
    srcs = ["src0", "src0", "src1", "src1"] if two else ["src"] * 4
    lines += [f"def R0 : ℕ := 0x{R0:x}", "", f"def OFF : ℕ := 0x{OFF:x}", "",
              f"theorem R0_eq : R0 = pkw 16 (fun j => 4 * (j % {m}) + 2 * (j / {m} / 2)) (4 * {m}) := by",
              "  decide +kernel", "",
              f"theorem OFF_eq : OFF = pkw 16 (fun j => 2 * (j / {m} % 2)) (4 * {m}) := by",
              "  decide +kernel", ""]
    if nine:
        m1 = m // 3
        lines += ["/-- The source columns of label `k`, in fields of 16 bits. -/",
                  "def sv (k : ℕ) : ℕ :=",
                  f"  svec ONES14 {m1} {m} {o.nine_fr} DL (arr CW (Nat.mul 2 {m}) {NINE_CC} (k % {m1})) {Ss} "
                  f"(k % {m1}) (k / {m1})", "",
                  f"theorem sv_eq (s k : ℕ) (hk : k < {m}) : sv k = pkw 16 (g s k) {m} := by",
                  "  unfold sv", "  rw [ONES14_eq]",
                  f"  exact svec_eq (N := 16384) (d := {ds}) rfl (by decide) (by decide) (by decide) (by decide)",
                  f"    {Ss}_ok {o.nine_fr} DL_ok (eq_pkw (w := 16) (n := {m}) DL_lt) _ (Nat.mod_lt _ (by decide))",
                  "    (by omega)", "",
                  "/-- The source columns of the four slots of record `t`. -/",
                  "def SV (t : ℕ) : List ℕ := [sv (L t 0), sv (L t 1), sv (L t 2), sv (L t 3)]", "",
                  f"theorem SV_eq (t s : ℕ) (ht : t < {m}) (hs : s < 4) : "
                  f"(SV t).getD s 0 = pkw 16 (g s (L t s)) {m} :=",
                  f"  getD4 (F := fun s => pkw 16 (g s (L t s)) {m})",
                  "    " + " ".join(f"(sv_eq _ _ (L_lt t {s} ht (by decide)))" for s in range(4)) + " hs", ""]
    else:
        lines += [
              "/-- The source columns of the four slots of record `t`, in fields of 16 bits. -/",
              "def SV (t : ℕ) : List ℕ :=",
              "  [" + ", ".join(f"cvec {bits} {m} ({srcs[s]}.getD (L t {s}) 0) {Ss}" for s in range(4)) + "]", "",
              f"theorem SV_eq (t s : ℕ) (_ : t < {m}) (hs : s < 4) : (SV t).getD s 0 = pkw 16 (g s (L t s)) {m} := by",
              f"  have e : ∀ x, cvec {bits} {m} x {Ss} = pkw 16 (fw {bits} x) {m} := fun x =>",
              f"    cvec_eq (d := {ds}) (by decide) (by decide) {Ss}_ok",
              "  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>",
              "    exact (e _).trans (pkw_congr fun i _ => (fldw_eq _ _ i).symm)", ""]
    # Lower levels.
    order = 4 * m
    T = m
    top = None
    if len(steps) > 1:
        lines += hexlist("w1", [full_word(r, c) for r, c in o.levels[0][2]])
        lines += [f"def P1r (t j : ℕ) : ℕ := row1 {m} (dig1r w1 {m} 0) t (j / {m}) (j % {m})",
                  f"def P1c (t j : ℕ) : ℕ := col1 {m} g L (dig1c w1 {m} 0) t (j / {m}) (j % {m})", "",
                  f"theorem orb1' : Orb {4 * m} {m} P1r P1c :=",
                  f"  orb1 (by decide) g_lt g_inj L_lt L_inj (dig1r w1 {m} 0) (dig1c w1 {m} 0)", "",
                  f"def P1Rp (t : ℕ) : ℕ := lev1R ONES {m} (w1.getD t 0) R0 {S1}", "",
                  f"def P1Cp (t : ℕ) : ℕ := lev1C ONES {m} (w1.getD t 0) OFF {S1} (SV t)", "",
                  f"theorem P1Rp_eq (t : ℕ) (_ : t < {m}) : P1Rp t = pkw 16 (P1r t) {4 * m} := by",
                  "  unfold P1Rp", "  rw [ONES_eq]",
                  f"  exact lev1R_eq (N := {N0}) (d := {d1}) {dec4} {S1}_ok w1 t R0_eq", "",
                  f"theorem P1Cp_eq (t : ℕ) (ht : t < {m}) : P1Cp t = pkw 16 (P1c t) {4 * m} := by",
                  "  unfold P1Cp", "  rw [ONES_eq]",
                  f"  exact lev1C_eq (N := {N0}) (d := {d1}) (g := g) (L := L) {dec4} {S1}_ok w1 t",
                  "    (fun s i hs hi => g_lt s _ i hs (L_lt t s ht hs) hi) rfl (fun s hs => SV_eq t s ht hs) OFF_eq", ""]
        prev = "1"
        for idx, (step, _, digits, data) in enumerate(o.levels[1:-1], start=2):
            M = order
            orbp = f"orb{prev}{chr(39) if prev == '1' else ''}"
            if step == "D":
                dD = dbits(2 * M)
                SD = spread(2, dD)
                lines += declist(f"pd{idx}", data)
                lines += hexlist(f"w{idx}", [full_word(r, c) for r, c in digits])
                lines += [f"def P{idx}r (t j : ℕ) : ℕ := rowD {M} P{prev}r (kapL pd{idx}) "
                          f"(digDr w{idx} {M} 0) (t / 2) (t % 2) (j / {M}) (j % {M})",
                          f"def P{idx}c (t j : ℕ) : ℕ := colD {M} P{prev}c (kapL pd{idx}) "
                          f"(digDc w{idx} {M} 0) (t / 2) (t % 2) (j / {M}) (j % {M})", "",
                          f"theorem orb{idx} : Orb {2 * M} {2 * T} P{idx}r P{idx}c :=",
                          f"  orbD (kap := kapL pd{idx}) (by decide) (by decide) {orbp}",
                          "    (fun _ _ _ _ _ _ hh hh' h2 h2' => kapOf_valid _ _ _ _ _ hh hh' h2 h2')",
                          f"    (digDr w{idx} {M} 0) (digDc w{idx} {M} 0)", ""]
                for rc, RC, lev, ix in (("r", "R", "levDR", 1), ("c", "C", "levDC", 2)):
                    lines += [f"def P{idx}{RC}p (t : ℕ) : ℕ :=",
                              f"  {lev} ONES {M} (P{prev}{RC}p (t / 2)) (kapL pd{idx} (t / 2) (t % 2) 0) "
                              f"(kapL pd{idx} (t / 2) (t % 2) 1)",
                              f"    (w{idx}.getD t 0) {SD}", "",
                              f"theorem P{idx}{RC}p_eq (t : ℕ) (ht : t < {2 * T}) : "
                              f"P{idx}{RC}p t = pkw 16 (P{idx}{rc} t) {2 * M} := by",
                              f"  unfold P{idx}{RC}p", "  rw [ONES_eq]",
                              f"  exact {lev}_eq (N := {N0}) (d := {dD}) (P{rc} := P{prev}{rc}) (kap := kapL pd{idx}) "
                              f"{dec4} {SD}_ok w{idx} t",
                              f"    (fun i hi => ({orbp}.lt (t / 2) i (by omega) hi).{ix}) "
                              f"(P{prev}{RC}p_eq (t / 2) (by omega))", ""]
                order, T = 2 * M, 2 * T
            else:
                dM = dbits(4 * M)
                SM = spread(2, dM)
                lines += hexlist(f"bm{idx}", data, 16)
                lines += hexlist(f"w{idx}", [full_word(r, c) for r, c in digits])
                lines += [f"def P{idx}r (t j : ℕ) : ℕ := rowM {M} P{prev}r (labM bm{idx}) "
                          f"(digMr w{idx} {M} 0) (t / 4) (t % 4) (j / {M}) (j % {M})",
                          f"def P{idx}c (t j : ℕ) : ℕ := colM {M} P{prev}c (labM bm{idx}) "
                          f"(digMc w{idx} {M} 0) (t / 4) (t % 4) (j / {M}) (j % {M})", "",
                          f"theorem orb{idx} : Orb {4 * M} {4 * T} P{idx}r P{idx}c :=",
                          f"  orbM (lam := labM bm{idx}) (by decide) (by decide) {orbp}",
                          "    (fun _ _ _ _ _ hq hq' _ => labM_valid _ _ _ _ _ hq hq')",
                          f"    (digMr w{idx} {M} 0) (digMc w{idx} {M} 0)", ""]
                for rc, RC, lev, ix in (("r", "R", "levMRf", 1), ("c", "C", "levMCf", 2)):
                    labs4 = " ".join(f"(labM bm{idx} (t / 4) (t % 4) {s})" for s in range(4))
                    lines += [f"def P{idx}{RC}p (t : ℕ) : ℕ :=",
                              f"  {lev} ONES {M} (P{prev}{RC}p (t / 4)) {labs4}",
                              f"    (w{idx}.getD t 0) {SM}", "",
                              f"theorem P{idx}{RC}p_eq (t : ℕ) (ht : t < {4 * T}) : "
                              f"P{idx}{RC}p t = pkw 16 (P{idx}{rc} t) {4 * M} := by",
                              f"  unfold P{idx}{RC}p", "  rw [ONES_eq]",
                              f"  exact {lev}_eq (N := {N0}) (d := {dM}) (P{rc} := P{prev}{rc}) (lam := labM bm{idx}) "
                              f"{dec4} {SM}_ok w{idx} t",
                              f"    (fun i hi => ({orbp}.lt (t / 4) i (by omega) hi).{ix}) "
                              f"(P{prev}{RC}p_eq (t / 4) (by omega))", ""]
                order, T = 4 * M, 4 * T
            prev = str(idx)
        top = prev
    orb_name = f"orb{top}{chr(39) if top == '1' else ''}" if top else None
    # The last level.
    last = o.levels[-1]
    M = order
    if kind == "M":
        dP = dbits(M)
        SP = spread(4, dP)
        S = net_take(4 * M)
        T = len(last[3])
        lines += hexlist("bmL", last[3], 16)
        labs4 = " ".join(f"(labM bmL t q {s})" for s in range(4))
        concl = (f"AllApart (4 * {M}) (fun j => rowM {M} P{top}r (labM bmL) dr (T0 + u) q (j / {M}) (j % {M}))\n"
                 f"        (fun j => colM {M} P{top}c (labM bmL) dc (T0 + u) q (j / {M}) (j % {M}))")
        lines += ["/-- The check of class `4t + q` of the last level, from the digit words `ws` of "
                  "the block from `t0`. -/",
                  "def chkP (ws : List ℕ) (t0 t q : ℕ) : Bool :=",
                  f"  mchk ONES (NET.take {S}) {M} {SP} (P{top}Rp t) (P{top}Cp t) {labs4}",
                  "    (ws.getD (Nat.add (Nat.mul 4 (Nat.sub t t0)) q) 0)", "",
                  f"theorem blkE {{t0 c : ℕ}} (hc : t0 + c ≤ {T}) (ws : List ℕ) "
                  "(h : blk 4 (chkP ws t0) t0 c = true) :",
                  "    ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u q, u < c → q < 4 →",
                  "      " + concl.replace("T0", "t0") + " := by",
                  "  unfold chkP at h", "  rw [ONES_eq] at h",
                  f"  exact mblk_spec (N0 := {N0}) (d := {dP}) (T := {T}) (Pr := P{top}r) (Pc := P{top}c) "
                  "(lam := labM bmL)",
                  f"    (PR := P{top}Rp) (PC := P{top}Cp) {dec4} {SP}_ok {netok} ws",
                  f"    (fun t i ht hi => {orb_name}.lt t i ht hi) P{top}Rp_eq P{top}Cp_eq hc h", ""]
        per, K = 4 * n, 4
        sub = 4
        e_hyp = lambda k, c: (f"∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u q, u < min {c} ({T} - {k} * {c}) → q < 4 →\n"
                              "    " + concl.replace("T0", f"{k} * {c}"))
    elif kind == "D":
        dD = dbits(2 * M)
        SD = spread(2, dD)
        S = net_take(2 * M)
        T = len(last[3])
        lines += declist("pdL", last[3])
        concl = (f"AllApart (2 * {M}) (fun j => rowD {M} P{top}r (kapL pdL) dr (T0 + u) h (j / {M}) (j % {M}))\n"
                 f"        (fun j => colD {M} P{top}c (kapL pdL) dc (T0 + u) h (j / {M}) (j % {M}))")
        lines += ["/-- The check of class `2t + h` of the last level, from the digit words `ws` of "
                  "the block from `t0`. -/",
                  "def chkP (ws : List ℕ) (t0 t h : ℕ) : Bool :=",
                  f"  dLchk ONES (NET.take {S}) {M} {SD} (P{top}Rp t) (P{top}Cp t) (kapL pdL t h 0) "
                  "(kapL pdL t h 1)",
                  "    (ws.getD (Nat.add (Nat.mul 2 (Nat.sub t t0)) h) 0)", "",
                  f"theorem blkE {{t0 c : ℕ}} (hc : t0 + c ≤ {T}) (ws : List ℕ) "
                  "(h : blk 2 (chkP ws t0) t0 c = true) :",
                  "    ∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u h, u < c → h < 2 →",
                  "      " + concl.replace("T0", "t0") + " := by",
                  "  unfold chkP at h", "  rw [ONES_eq] at h",
                  f"  exact dLblk_spec (N0 := {N0}) (d := {dD}) (T := {T}) (Pr := P{top}r) (Pc := P{top}c) "
                  "(kap := kapL pdL)",
                  f"    (PR := P{top}Rp) (PC := P{top}Cp) {dec4} {SD}_ok {netok} ws",
                  f"    (fun t i ht hi => {orb_name}.lt t i ht hi) P{top}Rp_eq P{top}Cp_eq hc h", ""]
        per, K = 2 * n, 2
        sub = 2
        e_hyp = lambda k, c: (f"∃ dr dc : ℕ → ℕ → ℕ → ℕ → Bool, ∀ u h, u < min {c} ({T} - {k} * {c}) → h < 2 →\n"
                              "    " + concl.replace("T0", f"{k} * {c}"))
    else:
        S = net_take(4 * m)
        T = m
        concl = (f"AllApart (4 * {m}) (fun j => row1 {m} dr (T0 + u) (j / {m}) (j % {m}))\n"
                 f"        (fun j => col1 {m} g L dc (T0 + u) (j / {m}) (j % {m}))")
    if kind == "1P":
        lines += ["/-- The check of class `t` of the first level as the last, with paired digits "
                  "from the words `ws` of the block from `t0`. -/",
                  "def chkP (ws : List ℕ) (t0 t _q : ℕ) : Bool :=",
                  f"  l1Pchk ONES14 NET14 {m} (ws.getD (Nat.sub t t0) 0) R0 OFF {Ss} (SV t)", "",
                  f"theorem blkE {{t0 c : ℕ}} (hc : t0 + c ≤ {m}) (ws : List ℕ) "
                  "(h : blk 1 (chkP ws t0) t0 c = true) :",
                  "    ∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < c →",
                  "      " + concl.replace("T0", "t0") + " := by",
                  "  unfold chkP at h", "  rw [ONES14_eq] at h",
                  f"  exact l1Pblk_spec (N0 := 16384) (d := {ds}) (g := g) (L := L) (SV := SV) {dec4} {Ss}_ok",
                  "    NET14_ok ws (fun t s i ht hs hi => g_lt s _ i hs (L_lt t s ht hs) hi)",
                  "    (fun _ _ => rfl) SV_eq R0_eq OFF_eq hc h", ""]
        per, K = n, 1
        sub = 1
        e_hyp = lambda k, c: (f"∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < min {c} ({m} - {k} * {c}) →\n"
                              "    " + concl.replace("T0", f"{k} * {c}"))
    elif kind == "1":
        lines += ["/-- The check of class `t` of the first level as the last, from the digit words "
                  "`ws` of the block from `t0`. -/",
                  "def chkP (ws : List ℕ) (t0 t _q : ℕ) : Bool :=",
                  f"  l1chk ONES (NET.take {S}) {m} (ws.getD (Nat.sub t t0) 0) R0 OFF {S1} (SV t)", "",
                  f"theorem blkE {{t0 c : ℕ}} (hc : t0 + c ≤ {m}) (ws : List ℕ) "
                  "(h : blk 1 (chkP ws t0) t0 c = true) :",
                  "    ∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < c →",
                  "      " + concl.replace("T0", "t0") + " := by",
                  "  unfold chkP at h", "  rw [ONES_eq] at h",
                  f"  exact l1blk_spec (N0 := {N0}) (d := {d1}) (g := g) (L := L) (SV := SV) {dec4} {S1}_ok",
                  f"    {netok} ws (fun t s i ht hs hi => g_lt s _ i hs (L_lt t s ht hs) hi)",
                  "    (fun _ _ => rfl) SV_eq R0_eq OFF_eq hc h", ""]
        per, K = n, 1
        sub = 1
        e_hyp = lambda k, c: (f"∃ dr dc : ℕ → ℕ → ℕ → Bool, ∀ u, u < min {c} ({m} - {k} * {c}) →\n"
                              "    " + concl.replace("T0", f"{k} * {c}"))
    lines += [f"end {ns}", ""]
    (d / "Base.lean").write_text("\n".join(lines))
    # Parts.
    words = last_words(o, kind)
    c = max(1, CELLS // per)
    nb = -(-T // c)
    blocks_per_part = max(1, PART_CELLS // (c * per))
    parts = []
    for p0 in range(0, nb, blocks_per_part):
        k_range = range(p0, min(nb, p0 + blocks_per_part))
        pl = header([f"public import {ns}.Base"],
                    f"Generated by `scripts/gen_lifts.py`: checks of the last level of order `{n}`.")
        pl += [f"namespace {ns}", ""]
        for k in k_range:
            t0 = k * c
            cnt = min(c, T - t0)
            pl += hexlist(f"d{k}", words[t0 * sub:(t0 + cnt) * sub])
            pl += [f"theorem b{k} : blk {K} (chkP d{k} ({k} * {c})) ({k} * {c}) (min {c} ({T} - {k} * {c})) = true := by",
                   "  decide +kernel", "",
                   f"theorem e{k} : {e_hyp(k, c)} :=",
                   f"  blkE (by decide) d{k} b{k}", ""]
        pl += [f"end {ns}", ""]
        name = f"P{len(parts)}"
        (d / f"{name}.lean").write_text("\n".join(pl))
        parts.append((name, list(k_range)))
    for old in d.glob("P*.lean"):
        if old.stem not in {name for name, _ in parts}:
            old.unlink()
    # Assembly.
    al = header([f"public import {ns}.{name}" for name, _ in parts],
                f"Generated by `scripts/gen_lifts.py`: the lift of order `{n}`.")
    al += [f"namespace {ns}", "", "set_option maxRecDepth 100000 in",
           f"theorem colorable : (queenGraph {n}).Colorable {n} :="]
    chain = forall_term([f"e{k}" for k in range(nb)])
    if kind == "M":
        al += [f"  colorable_of_liftM (M := {M}) (T := {T}) (lam := labM bmL) (by decide) rfl {orb_name}",
               "    (fun _ _ _ _ _ hq hq' _ => labM_valid _ _ _ _ _ hq hq')",
               f"    {c} {nb} (by decide) {chain}"]
    elif kind == "D":
        al += [f"  colorable_of_liftD (M := {M}) (T := {T}) (kap := kapL pdL) (by decide) rfl {orb_name}",
               "    (fun _ _ _ _ _ _ hh hh' h2 h2' => kapOf_valid _ _ _ _ _ hh hh' h2 h2')",
               f"    {c} {nb} (by decide) {chain}"]
    else:
        al += [f"  colorable_of_lift1 (m := {m}) (by decide) g_lt g_inj L_lt L_inj",
               f"    {c} {nb} (by decide) {chain}"]
    al += ["", f"end {ns}", ""]
    (out_dir / f"N{n}.lean").write_text("\n".join(al))


def write_index(out_dir):
    orders = sorted(int(p.stem[1:]) for p in out_dir.glob("N*.lean") if p.stem[1:].isdigit())
    out = ["module", ""]
    out += [f"public import QueensChromatic.{out_dir.name}.N{n}" for n in orders]
    out += ["", "/-! Generated by `scripts/gen_lifts.py`: the fourfold lifts. -/", "",
            "@[expose] public section", "", "namespace QueensChromatic", "",
            "/-- The orders with lift witnesses. -/",
            "def liftOrders : List ℕ := [" + ", ".join(map(str, orders)) + "]", "",
            "theorem lifts_witnessed : Witnessed liftOrders :="]
    out += [f"  witnessed_cons {out_dir.name}.N{n}.colorable <|" for n in orders]
    out += ["  witnessed_nil", "", "end QueensChromatic", ""]
    (out_dir.parent / f"{out_dir.name}.lean").write_text("\n".join(out))


def main():
    vdir = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(vdir))
    import verify
    out_dir = Path(sys.argv[2])
    args = sys.argv[3:]
    do_check = "--check" in args
    orders = [int(a) for a in args if a != "--check"] or sorted(
        [2304, 2916, 3456, 4608, 5184, 5832, 6912, 7776, 8748] + RECOVERED)
    for n in orders:
        o = Order()
        o.verify = verify
        o.vdir = vdir
        if n == 8748:
            build_column_pairs(o)
        elif n == 2916:
            build_records(o, 5832, first_only=True)
        elif n in RECOVERED:
            build_board(o, n)
        else:
            build_records(o, n)
        if do_check:
            check(o)
        write(o, out_dir)
        print(f"N{n}: last level {last_kind(o)}", flush=True)
    write_index(out_dir)
    print("spreading masks:", " ".join(f"{a},{d}" for a, d in sorted(SPREADS)))


if __name__ == "__main__":
    main()
