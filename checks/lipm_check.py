#!/usr/bin/env python3
"""Independent numerical check of the LIPM counterexample.

Written by Claude (Anthropic) for the public release. It does not use Lean and
shares no code with the formal proof. It needs Python 3.9+ and numpy.

The two designs
---------------
Both have 32 two-level factors and 65,536 runs. A run is written as the set of
factors at the high level, so the runs of each design are the codewords of a
binary linear code of length 32 and dimension 16:

  D1: the second-order Reed-Muller code RM(2,5);
  D2: the extended quadratic-residue code of length 32.

Both codes are self-dual, so the defining contrast subgroup of each design (the
factor subsets whose product is constant over the runs) is the code itself.

What it checks
--------------
1. Each code, built from first principles, equals the span of the generator rows
   used in the Lean files (LIPM/LipmMasks.lean).
2. Each code has 65,536 words, is self-dual, and has weight distribution
   1, 620, 13888, 36518, 13888, 620, 1 at weights 0, 8, 12, 16, 20, 24, 32.
   So each design is regular with 65,536 distinct runs and resolution VIII.
3. The letter interaction pattern matrices are identical, entry for entry, under
   the identity matching of factors: for every word length s and every pair of
   factors i, j (including i = j), the number of defining words of length s that
   contain both is the same in D1 and D2. (Definition: Liu, Yang and Liu,
   J. Statist. Plann. Inference 141 (2011) 3055-3062.)
4. The designs are not isomorphic: in D1 every set of four factors lies in a
   defining word of length eight; in D2, 11,160 of the 35,960 four-sets do not.
   That number is unchanged by any relabelling of factors, reordering of runs
   or switching of levels.
5. Not formalised in Lean: deleting one factor from each design gives two
   regular designs with 31 factors and 65,536 runs (2^(31-15), resolution VIII)
   whose letter interaction pattern matrices are again identical and which are
   again not isomorphic (the numbers of four-sets of factors covered 0, 1, 2, ...
   times by defining words of length eight differ).

Run:  python3 checks/lipm_check.py
"""
import itertools
import json
import sys

import numpy as np

RM_ROWS = [0xffffffff, 0xaaaaaaaa, 0x88888888, 0xcccccccc, 0xa0a0a0a0, 0xc0c0c0c0, 0xf0f0f0f0, 0xaa00aa00,
           0xcc00cc00, 0xf000f000, 0xff00ff00, 0xaaaa0000, 0xcccc0000, 0xf0f00000, 0xff000000, 0xffff0000]
QR_ROWS = [0x921d47b6, 0xa43a8f6c, 0xc8751ed8, 0x90ea3db1, 0xa1d47b62, 0xc3a8f6c4, 0x8751ed89, 0x8ea3db12,
           0x9d47b624, 0xba8f6c48, 0xf51ed890, 0xea3db121, 0xd47b6243, 0xa8f6c487, 0xd1ed890e, 0xa3db121d]
WEIGHTS = [8, 12, 16, 20, 24, 32]


def basis_of(rows) -> list:
    basis = []
    for v in rows:
        for p in basis:
            v = min(v, v ^ p)
        if v:
            basis.append(v)
    return basis


def span(rows) -> np.ndarray:
    """All words in the binary span of the rows, sorted."""
    words = np.zeros(1, dtype=np.uint32)
    for g in basis_of(rows):                 # reduce first: 31 cyclic shifts span only 16 dimensions
        words = np.concatenate([words, words ^ np.uint32(g)])
    return np.sort(words)


def popcount(a: np.ndarray) -> np.ndarray:
    table = np.array([bin(i).count("1") for i in range(256)], dtype=np.uint8)
    return table[a.view(np.uint8).reshape(-1, 4)].sum(axis=1)


def rm_generators():
    """All-ones, the five coordinate functions and their ten pairwise products on GF(2)^5."""
    pts = range(32)
    gens = [sum(1 << x for x in pts)]
    for i in range(5):
        gens.append(sum(1 << x for x in pts if (x >> i) & 1))
    for i, j in itertools.combinations(range(5), 2):
        gens.append(sum(1 << x for x in pts if (x >> i) & 1 and (x >> j) & 1))
    return gens


def qr_generators():
    """Cyclic shifts of the non-zero squares modulo 31, each extended by coordinate 31."""
    squares = {(x * x) % 31 for x in range(1, 31)}
    return [(1 << 31) | sum(1 << ((a + s) % 31) for s in squares) for a in range(31)]


def describe(name, words):
    w = popcount(words)
    dist = {int(k): int(v) for k, v in zip(*np.unique(w, return_counts=True))}
    bits = ((words[:, None] >> np.arange(32, dtype=np.uint32)[None, :]) & 1).astype(np.int64)
    basis = basis_of(int(x) for x in words[1:])              # any spanning set will do for the dual test
    self_orth = all(bin(a & b).count("1") % 2 == 0 for a in basis for b in basis)
    lipm = {s: bits[w == s].T @ bits[w == s] for s in WEIGHTS}
    eights = words[w == 8]
    covered = set()
    for v in eights:
        supp = [i for i in range(32) if (int(v) >> i) & 1]
        covered.update(itertools.combinations(supp, 4))
    info = dict(words=len(words), dimension=len(basis), self_dual=bool(self_orth and len(basis) == 16),
                weight_distribution=dist, weight8_words=len(eights),
                four_sets_total=35960, four_sets_in_a_weight8_word=len(covered),
                four_sets_in_no_weight8_word=35960 - len(covered),
                first_four_factors_covered=(0, 1, 2, 3) in covered)
    print(name, json.dumps(info))
    return info, lipm


def shortened_profile(words: np.ndarray):
    """Delete factor 31. The defining words of the smaller design are the codewords that avoid it."""
    sub = words[(words >> np.uint32(31)) & 1 == 0]
    w = popcount(sub)
    bits = ((sub[:, None] >> np.arange(31, dtype=np.uint32)[None, :]) & 1).astype(np.int64)
    lipm = {s: bits[w == s].T @ bits[w == s] for s in WEIGHTS[:-1]}
    cover = {}
    for v in sub[w == 8]:
        supp = [i for i in range(31) if (int(v) >> i) & 1]
        for quad in itertools.combinations(supp, 4):
            cover[quad] = cover.get(quad, 0) + 1
    hist = {0: 31465 - len(cover)}                      # C(31,4) = 31465 four-sets of factors
    for c in cover.values():
        hist[c] = hist.get(c, 0) + 1
    dist = {int(k): int(v) for k, v in zip(*np.unique(w, return_counts=True))}
    return dict(defining_words=len(sub), weight_distribution=dist,
                four_set_cover_histogram={int(k): int(v) for k, v in sorted(hist.items())}), lipm


def main() -> int:
    rm, qr = span(rm_generators()), span(qr_generators())
    assert np.array_equal(rm, span(RM_ROWS)), "RM(2,5) differs from the span of the Lean rows"
    assert np.array_equal(qr, span(QR_ROWS)), "QR(32) differs from the span of the Lean rows"
    print("1. both codes equal the spans of the generator rows in LIPM/LipmMasks.lean: OK")

    rm_info, rm_lipm = describe("   RM(2,5):", rm)
    qr_info, qr_lipm = describe("   QR(32): ", qr)
    expected = {0: 1, 8: 620, 12: 13888, 16: 36518, 20: 13888, 24: 620, 32: 1}
    for info in (rm_info, qr_info):
        assert info["words"] == 65536 and info["self_dual"] and info["weight_distribution"] == expected
    print("2. 65,536 runs, self-dual, resolution VIII, common weight distribution: OK")

    for s in WEIGHTS:
        assert np.array_equal(rm_lipm[s], qr_lipm[s]), f"LIPM differs at word length {s}"
    table = {s: dict(through_one_factor=int(rm_lipm[s][0, 0]), through_two_factors=int(rm_lipm[s][0, 1]),
                     constant_on_diagonal=bool(len(set(np.diag(rm_lipm[s]).tolist())) == 1),
                     constant_off_diagonal=bool(len(set(rm_lipm[s][~np.eye(32, dtype=bool)].tolist())) == 1))
             for s in WEIGHTS}
    print("3. letter interaction pattern matrices identical at every word length, identity matching: OK")
    print("   entries (words through one factor, through two factors):",
          {s: (t["through_one_factor"], t["through_two_factors"]) for s, t in table.items()})

    assert rm_info["four_sets_in_no_weight8_word"] == 0
    assert qr_info["four_sets_in_no_weight8_word"] == 11160 and not qr_info["first_four_factors_covered"]
    print("4. four-sets in no defining word of length eight: D1 has 0, D2 has 11,160 of 35,960: not isomorphic: OK")

    rm31, rm31_lipm = shortened_profile(rm)
    qr31, qr31_lipm = shortened_profile(qr)
    assert rm31["defining_words"] == qr31["defining_words"] == 32768
    assert rm31["weight_distribution"] == qr31["weight_distribution"] and min(k for k in rm31["weight_distribution"] if k) == 8
    for s in WEIGHTS[:-1]:
        assert np.array_equal(rm31_lipm[s], qr31_lipm[s]), f"31-factor LIPM differs at word length {s}"
    assert rm31["four_set_cover_histogram"] != qr31["four_set_cover_histogram"]
    print("5. one factor deleted (31 factors, 65,536 runs, resolution VIII): LIPMs identical, designs not isomorphic: OK")
    print("   four-set cover histograms {times covered: number of four-sets}:")
    print("   D1 minus a factor:", rm31["four_set_cover_histogram"])
    print("   D2 minus a factor:", qr31["four_set_cover_histogram"])

    with open("lipm_check_report.json", "w") as fh:
        json.dump(dict(rm=rm_info, qr=qr_info, lipm_entries=table, rm_31_factors=rm31, qr_31_factors=qr31), fh, indent=1)
    print("all checks passed; report written to lipm_check_report.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
