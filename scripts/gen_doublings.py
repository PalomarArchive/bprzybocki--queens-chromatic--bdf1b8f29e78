#!/usr/bin/env python3
"""Generate Lean modules for the doublings of odd-order sources.

Usage: gen_doublings.py VERIFICATION_DIR OUT_DIR [N...]
       gen_doublings.py VERIFICATION_DIR --boards BOARDS_DIR [N...]

VERIFICATION_DIR holds construct_doubling.py, construct_queens.py and their certificate files.
For each doubling of order n = 2m whose source is a phase coloring of order m = 3m1, the
output module QueensChromatic/Doublings/D<n>.lean stores the label matching (PM), the bits that
choose the square of class 2k in each row (BT, see Witness/Doubling.lean) and both sources in the
form `scolK` of Witness/SwarDbl.lean (the offsets DA, DB and the words CA, CB), and proves
(queenGraph n).Colorable n with `colorable_of_pkDoubling`. The doubling here is the transpose of
the one in construct_doubling.py. Without N, all such doublings are generated; the spreading
masks the modules use are printed last. With --boards, the doublings whose sources are explicit
boards or affine colorings are expanded into explicit boards (gen_boards.py). The index module
OUT_DIR.lean lists every module D<n>.lean in OUT_DIR. This script is not trusted: the kernel
checks its output.
"""

import sys
from itertools import permutations
from math import gcd
from pathlib import Path

CELLS = 36864
PH = list(permutations(range(3)))


def ibi(y, start, added):
    if y < start:
        return y
    if y < start + added:
        return start + (y - start) % 18
    return y - added


def entries(cd, cq, m1):
    certs = cd.odd_certificates()
    _, min_segment = cq.MINIMUMS[m1 % 6]
    out = []
    for u in range(m1):
        left = cq.reduced_length(u, min_segment)
        right = cq.reduced_length(m1 - 1 - u, min_segment)
        c = certs[left + right + 1, left]
        digits = sum(PH.index(row) << (3 * y) for y, row in enumerate(c.phases))
        la, ra = u - left, m1 - 1 - u - right
        ls = c.left_start if la else 0
        rs = c.right_start if ra else 0
        if not (0 <= ls < 65536 and 0 <= rs < 65536 and la < 65536 and ra < 65536):
            raise ValueError("insertion data out of range")
        out.append((digits, ls, rs, la, ra))
    return out


def src_col(m1, ent, k, row):
    """Column of color k in the given row of a row-insertion source."""
    i, a = divmod(row, 3)
    t, s = k % m1, k // m1
    digits, ls, rs, la, ra = ent[2 * t % m1]
    src = ibi(ibi(18 * i % m1, rs + la, ra), ls, la)
    phase = PH[(digits >> (3 * src)) % 8][a]
    j = (t + 10 * m1 - 9 * i - a) % m1
    q = (9 * i + a + j) // m1
    return (s + 36 - q - phase) % 3 * m1 + j


def source_kind(cd, n):
    """'odd' or 'nine' for the formula sources handled here, else None."""
    cert = cd.load_certificates()[n]
    m = n // 2
    if cert.source_index != -1 or gcd(m, 6) == 1 or m % 3:
        return None
    if cert.even_orientation < 4 or cert.odd_orientation < 4:
        return None
    import construct_odd_nine
    return "nine" if construct_odd_nine.supports(m // 3) else "odd"


def nine_tables(m1):
    """The phase tables of construct_odd_nine.coloring_rows(m1), as digit lists."""
    import construct_odd_nine as c9
    wanted = {u: (c9.reduced_length(u) + c9.reduced_length(m1 - 1 - u) + 1, c9.reduced_length(u))
              for u in range(m1)}
    seeds = {}
    for m0, u0, phases in c9.read_certificates():
        if (m0, u0) in wanted.values():
            seeds[m0, u0] = phases.translate(bytes.maketrans(c9.PHASE_DIGITS, bytes(range(6))))
    tables = []
    for u, (m0, u0) in wanted.items():
        left_added = u - u0
        phases = c9.expand(seeds[m0, u0], u0, left_added, left=True)
        tables.append(list(c9.expand(phases, u, m1 - m0 - left_added, left=False)))
    return tables


def nine_col(m1, inv, tables, k, row):
    """Column of color k in the given row of a construct_odd_nine source."""
    y = 20 * (row // 3 + row % 3) % m1
    lift = (y + m1 * PH[tables[4 * k % m1][y]][row % 3]) * inv
    return (k + 3 * m1 - lift % (3 * m1)) % (3 * m1)


def data(cd, cq, n, kind):
    cert = cd.load_certificates()[n]
    m = n // 2
    m1 = m // 3
    _, shift, e, o, matching = cert
    if kind == "odd":
        ent = entries(cd, cq, m1)
        col = lambda k, row: src_col(m1, ent, k, row)
        tab = [la | ra << 16 | ls << 32 | rs << 48 | digits << 64 for digits, ls, rs, la, ra in ent]
    else:
        tables = nine_tables(m1)
        inv = pow(4, -1, m)
        col = lambda k, row: nine_col(m1, inv, tables, k, row)
        tab = [sum(d << (3 * y) for y, d in enumerate(t)) for t in tables]
    source = cd.source_rows(m, -1)
    for row in range(m):
        for c, color in enumerate(source[row]):
            if col(color, row) != c:
                raise ValueError(f"order {n}: source formula mismatch")
    flp = lambda b, x: m - 1 - x if b else x
    fr, fc, fr2, fc2 = e & 1, e >> 1 & 1, o & 1, o >> 1 & 1
    A = lambda k, j: flp(fr, col(k, (flp(fc, j) + shift) % m))
    B = lambda k, j: flp(fr2, col(matching[k], (flp(fc2, m - 1 - j) + shift) % m))
    board = cd.check_certificate(n, cert, make_board=True)
    # rho[color][column] is the row of the square; it is the transposed class.
    rho = [[0] * n for _ in range(n)]
    for r, row in enumerate(board):
        for c, color in enumerate(row):
            rho[color][c] = r
    bits = []
    for k in range(m):
        word = 0
        for j in range(m):
            even, odd = 2 * A(k, j), 2 * B(k, j) + 1
            pair = (rho[2 * k][2 * j], rho[2 * k][n - 1 - 2 * j])
            if pair == (odd, even):
                word |= 1 << j
            elif pair != (even, odd):
                raise ValueError(f"order {n}: label {k} does not match the sources")
        bits.append(word)
    return m, m1, fr, fr2, A, B, list(matching), bits


def forall_term(names):
    term = "forall_lt_zero"
    for name in names:
        term = f"(forall_lt_succ {term} {name})"
    return term


def dbits(x):
    """The least `d` with `x ≤ 2 ^ d`."""
    return max(1, (x - 1).bit_length())


def pk(vals):
    return sum(v << (16 * i) for i, v in enumerate(vals))


def source_data(m, m1, fr, col):
    """`δ` and the words `c` with `col k j = rf fr m (((s + c j) % 3) m₁ + (t + δ j) % m₁)` for
    `k = t + m₁ s` (`scolK` of Witness/SwarDbl.lean)."""
    x = lambda k, j: m - 1 - col(k, j) if fr else col(k, j)
    delta = [x(0, j) % m1 for j in range(m)]
    cw = [sum((x(t, j) // m1) << (2 * j) for j in range(m)) for t in range(m1)]
    for k in range(m):
        t, s = k % m1, k // m1
        for j in range(m):
            c = cw[t] >> (2 * j) & 3
            if x(k, j) != (s + c) % 3 * m1 + (t + delta[j]) % m1:
                raise ValueError("the source is not of the form of scolK")
    return delta, cw


def hexlist(name, xs):
    return [f"private def {name} : List ℕ := [", ",\n".join(f"  0x{x:x}" for x in xs) + "]", ""]


def module(n, m, m1, fr, fr2, A, B, matching, bits):
    b = max(1, min(m, CELLS // n))
    nb = -(-m // b)
    inv = [0] * m
    for k, k2 in enumerate(matching):
        inv[k2] = k
    dA, cA = source_data(m, m1, fr, A)
    dB, cB = source_data(m, m1, fr2, lambda k2, j: B(inv[k2], j))
    D = dbits(2 * m)
    S = D * (D + 1) // 2
    d = dbits(m)
    CC, BC = 16, 32
    chunk = lambda ws, w, c: [sum(x << (w * i) for i, x in enumerate(ws[a:a + c])) for a in range(0, len(ws), c)]
    rw = pk([2 * p if p < m else n - 1 - 2 * (p - m) for p in range(n)])
    bl = lambda x: "true" if x else "false"
    out = ["module", "", "public import QueensChromatic.Witness.SwarDbl",
           "public import QueensChromatic.Swar.Data", "",
           f"/-! Generated by `scripts/gen_doublings.py`: the doubling of order `{n}`. -/", "",
           "public section", "", "namespace QueensChromatic.Doublings", "",
           "open QueensChromatic.Swar", "", "set_option maxRecDepth 100000", "",
           f"private def PM : ℕ := 0x{pk(matching):x}", "", *hexlist("BT", chunk(bits, m, BC)),
           f"private def DA : ℕ := 0x{pk(dA):x}", "", f"private def DB : ℕ := 0x{pk(dB):x}", "",
           *hexlist("CA", chunk(cA, 2 * m, CC)), *hexlist("CB", chunk(cB, 2 * m, CC)),
           f"private def RW : ℕ := 0x{rw:x}", "",
           f"private theorem RW_eq : RW = pkw 16 (drowF {m}) (2 * {m}) := by decide +kernel", "",
           f"private theorem DA_lt : DA < 2 ^ (16 * {m}) := by decide +kernel", "",
           f"private theorem DB_lt : DB < 2 ^ (16 * {m}) := by decide +kernel", "",
           f"private theorem DA_ok : ∀ j, j < {m} → fw 16 DA j < {m1} := by decide +kernel", "",
           f"private theorem DB_ok : ∀ j, j < {m} → fw 16 DB j < {m1} := by decide +kernel", "",
           f"private theorem PM_lt : PM < 2 ^ (16 * {m}) := by decide +kernel", "",
           f"private theorem PM_ok : ∀ k, k < {m} → fw 16 PM k < {m} := by decide +kernel", "",
           f"private theorem PM_inj : sortOK {m} ONES (NET.take {S}) PM = true := by decide +kernel", "",
           "/-- The check of the doubled class `2k`. -/",
           "private def chk (k : ℕ) : Bool :=",
           f"  dclsChk ONES (NET.take {S}) {m} {m1} RW {bl(fr)} {bl(fr2)} DA DB CA CB {CC} PM BT {BC} S1_{d} S2_{d} k",
           ""]
    for i in range(nb):
        out += [f"private theorem c{i} : blk 1 (fun k _ => chk k) ({i} * {b}) (min {b} ({m} - {i} * {b})) = true := by",
                "  decide +kernel", ""]
    out += ["set_option maxRecDepth 100000 in",
            f"theorem colorable_{n} : (queenGraph {n}).Colorable {n} :=",
            f"  colorable_of_pkDoubling (N0 := 8192) (m := {m}) (m1 := {m1}) (d := {d}) (B := {b}) (nb := {nb})",
            f"    rfl rfl (by decide) (by decide) (by decide) (by decide) S1_{d}_ok S2_{d}_ok",
            f"    (fun s hs => NET_ok s (List.mem_of_mem_take hs)) ONES_eq RW_eq {bl(fr)} {bl(fr2)} (eq_pkw DA_lt)",
            f"    (eq_pkw DB_lt) DA_ok DB_ok CA CB {CC} PM_lt PM_ok PM_inj BT {BC} (by decide)",
            f"    {forall_term([f'c{i}' for i in range(nb)])}", "",
            "end QueensChromatic.Doublings", ""]
    return "\n".join(out)


SPREADS = set()


def write_index(out_dir):
    orders = sorted(int(p.stem[1:]) for p in out_dir.glob("D*.lean") if p.stem[1:].isdigit())
    rows = [", ".join(map(str, orders[i:i + 16])) for i in range(0, len(orders), 16)]
    out = ["module", ""]
    out += [f"public import QueensChromatic.{out_dir.name}.D{n}" for n in orders]
    out += [
        "",
        "/-! Generated by `scripts/gen_doublings.py`: the doublings. -/",
        "",
        "@[expose] public section",
        "",
        "namespace QueensChromatic",
        "",
        "/-- The orders with doubling witnesses. -/",
        "def doublingOrders : List ℕ := [",
        ",\n".join("  " + r for r in rows) + "]",
        "",
        "theorem doublings_witnessed : Witnessed doublingOrders :=",
    ]
    out += [f"  witnessed_cons Doublings.colorable_{n} <|" for n in orders]
    out += ["  witnessed_nil", "", "end QueensChromatic", ""]
    (out_dir.parent / f"{out_dir.name}.lean").write_text("\n".join(out))


def main():
    sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
    import construct_doubling as cd
    import construct_queens as cq
    if sys.argv[2] == "--boards":
        sys.path.insert(0, str(Path(__file__).resolve().parent))
        import gen_boards
        out_dir = Path(sys.argv[3])
        certs = cd.load_certificates()
        orders = [int(a) for a in sys.argv[4:]] or sorted(
            n for n in certs if source_kind(cd, n) is None)
        for n in orders:
            board = cd.check_certificate(n, certs[n], make_board=True)
            (out_dir / f"N{n}.lean").write_text(gen_boards.module(n, gen_boards.classes(n, board)))
            print(f"N{n}.lean")
        gen_boards.write_index(out_dir)
        return
    out_dir = Path(sys.argv[2])
    orders = [int(a) for a in sys.argv[3:]] or sorted(
        n for n in cd.load_certificates() if source_kind(cd, n))
    for n in orders:
        kind = source_kind(cd, n)
        if kind is None:
            raise SystemExit(f"order {n} is not a doubling of a formula source")
        dat = data(cd, cq, n, kind)
        SPREADS.add(dbits(dat[0]))
        (out_dir / f"D{n}.lean").write_text(module(n, *dat))
        print(f"D{n}.lean", flush=True)
    write_index(out_dir)
    print("spreading masks:", " ".join(f"1,{d} 2,{d}" for d in sorted(SPREADS)))


if __name__ == "__main__":
    main()
