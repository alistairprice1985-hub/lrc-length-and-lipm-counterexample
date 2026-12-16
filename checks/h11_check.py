#!/usr/bin/env python3
"""Independent numerical checks for the H11 length formula.

Written by Claude (Anthropic) for the public release. It does not use Lean and
shares no code with the formal proof. It needs Python 3.9+ and numpy.

What it checks
--------------
1. For every redundancy b <= B_ALL and every q, it builds a parity-check matrix
   with bound(b, q) columns by the construction in the note (unit columns plus,
   where they help, a balanced family of weight-3 columns), and then verifies
   from first principles, by exhaustive search over all 2^b - 1 parity checks,
   that the columns are distinct and non-zero, that no three sum to zero
   (distance at least four), and that every coordinate lies in a check of
   weight at most q (locality at most q - 1). This tests the "a code of this
   length exists" half of the theorem. It does not test the upper bound.
2. For seven parameter sets discussed in the note it builds a code of the exact
   length n and verifies that it is an [n, n - b, 4] code (rank exactly b,
   distance exactly four, no zero coordinate) with locality q - 1.
3. It evaluates the formula against the locality given by the construction of
   Li, Yang, Rao and Fu (Finite Fields Appl. 72 (2021) 101793; Lemmas 2 and 3
   and Theorem 1), for 5 <= m <= 14.

Run:  python3 checks/h11_check.py
"""
import json
import math
import sys

import numpy as np

B_ALL = 10          # every (b, q) with b <= B_ALL is built and verified


def bound(b: int, q: int) -> int:
    """The formula of the theorem (H11.bound in the Lean source)."""
    N = 1 << b
    if N <= 8 * q:
        return min(N // 2, q + N // 4)
    j = (N // q).bit_length() - 1
    return max(j * q, ((j + 1) * (q + (1 << (b - j)))) // 3)


def units(r: int, labels) -> list:
    """Column with one visible bit i < r and hidden label h (bits r, r+1, ...)."""
    return [(1 << i) | (h << r) for i in range(r) for h in labels]


def triples(r: int, d: int) -> list:
    """floor(r*d/3) columns with three visible bits, each visible bit used at most d times.

    List the visible coordinates 0..r-1 cyclically, d times over, and cut the
    list into consecutive blocks of three. A block starting in row t carries
    hidden label t, so two blocks with the same visible support differ in the label.
    """
    out = []
    for m in range((r * d) // 3):
        vis = 0
        for t in range(3):
            vis |= 1 << ((3 * m + t) % r)
        out.append(vis | (((3 * m) // r) << r))
    return out


def construct(b: int, q: int) -> list:
    """A column set of size bound(b, q), following the proof of attainment."""
    N = 1 << b
    if N <= 8 * q:
        if b == 1:
            return units(1, [0])
        if (1 << (b - 2)) <= q:
            return units(2, range(1 << (b - 2)))
        A = 1 << (b - 3)
        return units(3, range(A)) + triples(3, q - A)
    j = (N // q).bit_length() - 1
    if ((j + 1) * (q + (1 << (b - j)))) // 3 <= j * q:
        return units(j, range(q))
    A = 1 << (b - j - 1)
    return units(j + 1, range(A)) + triples(j + 1, q - A)


def parity_table(b: int, cols: np.ndarray) -> np.ndarray:
    """T[l-1, c] = <l, cols[c]> over GF(2), for every non-zero check l < 2^b."""
    lam = np.arange(1, 1 << b, dtype=np.uint32)
    x = np.bitwise_and.outer(lam, cols.astype(np.uint32))
    x ^= x >> 16
    x ^= x >> 8
    x ^= x >> 4
    x ^= x >> 2
    x ^= x >> 1
    return (x & 1).astype(np.uint8)


def rank_gf2(cols) -> int:
    basis = []
    for v in cols:
        for p in basis:
            v = min(v, v ^ p)
        if v:
            basis.append(v)
    return len(basis)


def verify(b: int, q: int, cols: list, exact: bool = False) -> dict:
    """Check the column set from first principles. Raises AssertionError on failure."""
    n = len(cols)
    arr = np.array(cols, dtype=np.uint32)
    assert len(set(cols)) == n and all(0 < c < (1 << b) for c in cols), "columns not distinct / non-zero"
    s = set(cols)
    x = np.bitwise_xor.outer(arr, arr)
    assert not np.isin(x[np.triu_indices(n, 1)], arr).any(), "three columns sum to zero"
    T = parity_table(b, arr)
    w = T.sum(axis=1)                        # weight of every non-zero dual word
    light = (w <= q)
    assert T[light].any(axis=0).all(), "some coordinate lies in no check of weight <= q"
    info = dict(b=b, q=q, n=n, locality=q - 1, min_check_weight=int(w.min()))
    if exact:
        assert rank_gf2(cols) == b, "rank is not b"
        assert int(w[w > 0].min()) >= 2, "a coordinate is identically zero"
        pair = x[np.triu_indices(n, 1)]
        assert len(np.unique(pair)) < len(pair), "no four columns sum to zero: distance exceeds four"
        # no smaller repair sets with THIS column set (the theorem says: with any)
        info["this_code_has_locality_exactly"] = int(max(w[T[:, c] == 1].min() for c in range(n))) - 1
    return info


def r_formula(m: int, n: int) -> int:
    q = 1
    while bound(m, q) < n:
        q += 1
    return q - 1


def r_li2021(m: int, n: int) -> int:
    """Locality of the code constructed by Li, Yang, Rao and Fu (2021) for an [n, n-m, 4] code."""
    assert m >= 5 and m + 2 <= n <= 2 ** (m - 1)
    if n <= 2 * (m - 1):
        return 1
    if n <= 3 * (m - 2):
        return 2
    if n <= 4 * (m - 2):
        return 3
    if n >= 3 * 2 ** (m - 3) + 1:
        return 2 ** (m - 2) - 1 - (2 ** (m - 1) - n)
    for i in range(3, m - 2):
        if 2 ** (i - 1) * (m - i + 1) + 1 <= n <= 2 ** i * (m - i):
            return math.ceil(n / (m - i)) - 1
    raise ValueError((m, n))


def main() -> int:
    report = {}

    # 1. the construction attains the formula, every b <= B_ALL and every q
    cases = 0
    for b in range(1, B_ALL + 1):
        for q in range(1, (1 << b) + 1):
            cols = construct(b, q)
            assert len(cols) == bound(b, q), (b, q, len(cols), bound(b, q))
            verify(b, q, cols)
            cases += 1
    report["construction_verified_cases"] = cases
    print(f"1. construction attains bound(b, q) and is a valid code: {cases} cases, b <= {B_ALL}: OK")

    # 2. codes of exact parameters [n, n-b, 4] with locality q-1
    named = [(6, 5, 17), (7, 5, 21), (8, 5, 26), (11, 9, 65), (11, 9, 66), (13, 17, 145), (13, 17, 146)]
    report["exact_codes"] = []
    for (b, q, n) in named:
        cols = construct(b, q)
        assert len(cols) >= n
        cols = cols[:n]                      # drop weight-3 columns from the end
        info = verify(b, q, cols, exact=True)
        info["columns_hex"] = [format(c, "x") for c in cols]
        info["li2021_locality"] = r_li2021(b, n)
        assert bound(b, q - 1) < n, "formula would allow smaller repair sets"
        report["exact_codes"].append(info)
        print(f"2. [{n},{n - b},4] code with locality {q - 1} verified "
              f"(2021 construction: {info['li2021_locality']}; formula forbids locality {q - 2})")

    # 3. formula against the 2021 construction
    total = better = worse = 0
    for m in range(5, 15):
        for n in range(m + 2, 2 ** (m - 1) + 1):
            a, c = r_formula(m, n), r_li2021(m, n)
            total += 1
            better += a < c
            worse += a > c
    report["li2021_comparison"] = dict(pairs=total, formula_smaller=better, formula_larger=worse)
    print(f"3. formula vs 2021 construction, 5 <= m <= 14: {total} pairs, "
          f"formula smaller in {better}, larger in {worse}")
    assert worse == 0

    with open("h11_check_report.json", "w") as fh:
        json.dump(report, fh, indent=1)
    print("all checks passed; report written to h11_check_report.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
