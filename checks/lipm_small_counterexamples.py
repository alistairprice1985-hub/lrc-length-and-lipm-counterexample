#!/usr/bin/env python3
"""Non-isomorphic regular two-level designs with identical letter interaction pattern matrices (LIPM).

Checks, with numpy only:
  (0) two designs with 64 runs and 28 factors (the smallest pair known to us);
  (1) four designs with 128 runs and 28 factors, and four with 128 runs and 36 factors, built from the four
      classes of bent functions in six variables;
  (2) two designs with 1,024 runs and 31 factors built from the Gold functions x^3 and x^5 on GF(32), and
      their 2,048-run, 32-factor extensions;
  (3) the two 32,768-run designs of Chen and Lin (1991, Table 1), with one generator corrected.

A design with n factors and 2^m runs is given by n distinct non-zero columns S[i] of F_2^m (ints).  Its defining
contrast subgroup is C = {T : XOR of S[i], i in T, is 0}.  M(i,j,w) = number of words of length w containing
factors i and j (i = j: containing i).  Each LIPM is computed exactly from the 2^m words of the dual code by a
character sum, and again, where C has at most 2^21 words, by listing every word of C.
Run:  python3 lipm_small_counterexamples.py        (about a minute, under 1 GB of memory)
"""
import itertools, collections
import numpy as np

# ---------------------------------------------------------------- exact LIPM from the dual code
def parity_table(m):
    a = np.arange(1 << m, dtype=np.int64); p = np.zeros(1 << m, dtype=np.int64)
    for b in range(m): p ^= (a >> b) & 1
    return p

def dual_words(S, m):
    """rows: the 2^m words d_u of the dual code, d_u(i) = <u, S[i]>"""
    return parity_table(m)[np.arange(1 << m, dtype=np.int64)[:, None] & np.asarray(S, dtype=np.int64)[None, :]]

def _polys(L):
    out = []
    for e in range(L + 1):
        p = [1]
        for _ in range(L - e): p = [a + b for a, b in zip(p + [0], [0] + p)]
        for _ in range(e):     p = [a - b for a, b in zip(p + [0], [0] + p)]
        out.append(p)
    return out

def lipm(S, m):
    """M[i][j] = tuple over w = 0..n of word counts, from
       sum_w M(i,j,w) y^w = 2^-m sum_u (-1)^(d_u(i)+d_u(j)) y^2 (1+y)^(n-2-e) (1-y)^e,  e = wt(d_u) - d_u(i) - d_u(j)."""
    X = dual_words(S, m); N, n = X.shape; wt = X.sum(1); sg = 1 - 2 * X
    P1, P2 = _polys(n - 1), _polys(n - 2); M = [[None] * n for _ in range(n)]; cache = {}
    def poly(key, hist, P, shift):
        if key not in cache:
            v = [0] * (n + 1)
            for e, c in enumerate(hist):
                if c:
                    for t, a in enumerate(P[e]): v[t + shift] += int(c) * a
            assert all(x % (1 << m) == 0 for x in v)
            cache[key] = tuple(x >> m for x in v)
        return cache[key]
    for i in range(n):
        h = np.rint(np.bincount(wt - X[:, i], weights=sg[:, i], minlength=n)[:n]).astype(np.int64)
        M[i][i] = poly((1,) + tuple(h), h, P1, 1)
        for j in range(i + 1, n):
            h = np.rint(np.bincount(wt - X[:, i] - X[:, j], weights=sg[:, i] * sg[:, j], minlength=n - 1)[:n - 1]).astype(np.int64)
            M[i][j] = M[j][i] = poly((2,) + tuple(h), h, P2, 2)
    return M

def constant(M):
    n = len(M)
    return len({M[i][i] for i in range(n)}) == 1 and len({M[i][j] for i in range(n) for j in range(i + 1, n)}) == 1

# ---------------------------------------------------------------- direct enumeration of the words
def code_basis(S):
    piv, out = {}, []
    for i, s in enumerate(S):
        v, c = int(s), 1 << i
        while v:
            p = v.bit_length() - 1
            if p in piv: v ^= piv[p][0]; c ^= piv[p][1]
            else: piv[p] = (v, c); break
        if v == 0: out.append(c)
    return out

def span(basis):
    a = np.zeros(1, dtype=np.uint64)
    for b in basis: a = np.concatenate([a, a ^ np.uint64(b)])
    return a

_PC = np.array([bin(i).count("1") for i in range(1 << 16)], dtype=np.int64)
def popcount(a):
    return sum(_PC[((a >> np.uint64(s)) & np.uint64(0xFFFF)).astype(np.int64)] for s in (0, 16, 32, 48))

def lipm_by_enumeration(words, n):
    wt = popcount(words); out = {}
    for w in sorted(set(wt.tolist()) - {0}):
        B = ((words[wt == w][:, None] >> np.arange(n, dtype=np.uint64)[None, :]) & np.uint64(1)).astype(np.float64)
        out[w] = np.rint(B.T @ B).astype(np.int64)
    return out

def agrees(M, E, n):
    return all(M[i][j][w] == (int(E[w][i, j]) if w in E else 0) for i in range(n) for j in range(n) for w in range(1, n + 1))

def cover_histogram(words, n, length, t):
    """histogram: number of t-sets of factors lying in exactly r words of the given length"""
    wt = popcount(words); c = collections.Counter()
    for x in words[wt == length].tolist():
        c.update(itertools.combinations([i for i in range(n) if (x >> i) & 1], t))
    h = collections.Counter(c.values()); total = 1
    for i in range(t): total = total * (n - i) // (i + 1)
    h[0] = total - len(c)
    return dict(sorted(h.items()))

def same_lipm(Ms):
    n = len(Ms[0])
    return all(M[i][j] == Ms[0][i][j] for M in Ms for i in range(n) for j in range(n))

# ---------------------------------------------------------------- (0) 64 runs, 28 factors, resolution III
# Factors = the vectors x of F_2^6 with  x1x2 + x3x4 + x5x6 = 1  (design A)  or  x1x2x3 + x1x4 + x2x5 + x3x6 = 1  (design B);
# x is stored as the integer with bit i-1 equal to x_i, and the factors of each design are listed in increasing order.
P64 = [0, 1, 6, 7, 12, 2, 14, 4, 19, 10, 25, 8, 13, 24, 9, 26, 17, 22, 5, 15, 11, 23, 16, 20, 21, 18, 3, 27]

def check_64():
    xs = np.arange(64); x1, x2, x3, x4, x5, x6 = [(xs >> i) & 1 for i in range(6)]
    SA = [int(x) for x in np.nonzero(x1*x2 ^ x3*x4 ^ x5*x6)[0]]
    SB = [int(x) for x in np.nonzero(x1*x2*x3 ^ x1*x4 ^ x2*x5 ^ x3*x6)[0]]
    assert len(SA) == len(SB) == 28 and sorted(P64) == list(range(28))
    MA, MB = lipm(SA, 6), lipm(SB, 6)
    assert all(MA[P64[i]][P64[j]] == MB[i][j] for i in range(28) for j in range(28))     # every entry, every word length
    for S, M in ((SA, MA), (SB, MB)):
        W = span(code_basis(S)); assert len(W) == 1 << 22 and agrees(M, lipm_by_enumeration(W, 28), 28)
    def planes(S):                                   # sets of seven factors closed under products
        Ss, out = set(S), set()
        for a, b, c in itertools.combinations(S, 3):
            if a ^ b != c:
                pl = frozenset([a, b, c, a ^ b, a ^ c, b ^ c, a ^ b ^ c])
                if pl <= Ss: out.add(pl)
        return len(out)
    pl = [planes(SA), planes(SB)]
    assert pl == [0, 8] and MA[0][0][3] == 6 and not any(MA[0][0][1:3])
    print("[64]   28 factors, 64 runs, resolution 3: after the relabelling P64 the two LIPMs agree at every entry (also confirmed on all"
          f" 4,194,304 words of each); sets of seven factors closed under products: {pl} (different, so the designs are not isomorphic)")

# ---------------------------------------------------------------- (1) bent functions in six variables: 128 runs
def bent_designs():
    xs = np.arange(64); x1, x2, x3, x4, x5, x6 = [(xs >> i) & 1 for i in range(6)]
    F = [x1*x2 ^ x3*x4 ^ x5*x6,
         x1*x2*x3 ^ x1*x4 ^ x2*x5 ^ x3*x6,
         x1*x2*x3 ^ x2*x4*x5 ^ x1*x2 ^ x1*x4 ^ x2*x6 ^ x3*x5 ^ x4*x5,
         x1*x2*x3 ^ x2*x4*x5 ^ x3*x4*x6 ^ x1*x4 ^ x2*x6 ^ x3*x4 ^ x3*x5 ^ x3*x6 ^ x4*x5 ^ x4*x6]
    par = parity_table(6)
    for f in F:                                       # bent: every Walsh coefficient is +8 or -8
        assert all(abs(int(((-1) ** (f ^ par[xs & u])).sum())) == 8 for u in range(64))
    return F

def flats3(T):
    """number of 3-dimensional affine subspaces of F_2^6 inside T"""
    Ts, seen = set(T), set()
    for a in T:
        for b, c, d in itertools.combinations([t for t in T if t > a], 3):
            p, q, r = a ^ b, a ^ c, a ^ d
            if p ^ q == r: continue
            fl = frozenset(a ^ (p * i) ^ (q * j) ^ (r * k) for i in (0, 1) for j in (0, 1) for k in (0, 1))
            if fl <= Ts and min(fl) == a: seen.add(fl)
    return len(seen)

def check_bent():
    F = bent_designs()
    for size in (28, 36):
        Ts = [[int(x) for x in np.nonzero(f if int(f.sum()) == size else 1 - f)[0]] for f in F]
        Ss = [[1 | (x << 1) for x in T] for T in Ts]              # columns (1, x), x in T: an even design, 2^7 runs
        Ms = [lipm(S, 7) for S in Ss]
        assert all(constant(M) for M in Ms) and same_lipm(Ms)
        short = [w for w in range(1, size + 1) if Ms[0][0][0][w]][:3]
        print(f"[bent] {size} factors, 128 runs: the four LIPMs are identical and constant; resolution {short[0]};"
              f" (diagonal, off-diagonal) at lengths {short}: {[(Ms[0][0][0][w], Ms[0][0][1][w]) for w in short]}")
        if size == 28:
            Ws = [span(code_basis(S)) for S in Ss]
            assert all(len(W) == 1 << 21 and agrees(M, lipm_by_enumeration(W, 28), 28) for W, M in zip(Ws, Ms))
            six = [cover_histogram(W, 28, 6, 4).get(6, 0) for W in Ws]
            assert len(set(six)) == 4
            print(f"       confirmed on all 2,097,152 words of each; four-factor sets lying in exactly six words of length 6: {six}"
                  " (four different values, so no two designs are isomorphic)")
        else:
            fl = [flats3(T) for T in Ts]
            assert len(set(fl)) == 4
            print(f"       sets of eight factors that carry 14 words of length 4: {fl} (four different values)")

# ---------------------------------------------------------------- (2) Gold functions on GF(32): 1,024 and 2,048 runs
def check_gold():
    exp = [1]
    for _ in range(30):
        v = exp[-1] << 1
        exp.append(v ^ 0b100101 if v & 32 else v)                # x^5 + x^2 + 1
    assert len(set(exp)) == 31
    S = {d: [exp[i] | (exp[(d * i) % 31] << 5) for i in range(31)] for d in (3, 5)}      # columns (x, x^d), x != 0
    Ms = [lipm(S[d], 10) for d in (3, 5)]; Ws = [span(code_basis(S[d])) for d in (3, 5)]
    assert all(constant(M) for M in Ms) and same_lipm(Ms)
    assert all(len(W) == 1 << 21 and agrees(M, lipm_by_enumeration(W, 31), 31) for W, M in zip(Ws, Ms))
    un = [cover_histogram(W, 31, 7, 4)[0] for W in Ws]
    assert un[0] != un[1] and Ms[0][0][0][5] > 0 and not any(Ms[0][0][0][1:5])
    print(f"[gold] 31 factors, 1,024 runs, resolution 5: the two LIPMs are identical and constant (also confirmed on all 2,097,152 words);"
          f" four-factor sets in no word of length 7: {un} (different, so the designs are not isomorphic)")
    E = {d: [1 | (x << 1) | ((exp[(d * exp.index(x)) % 31] if x else 0) << 6) for x in range(32)] for d in (3, 5)}   # (1, x, x^d)
    Me = [lipm(E[d], 11) for d in (3, 5)]
    assert all(constant(M) for M in Me) and same_lipm(Me) and Me[0][0][0][6] > 0 and not any(Me[0][0][0][1:6])
    print("       32 factors, 2,048 runs, resolution 6 (one factor added): the two LIPMs are again identical and constant")

# ---------------------------------------------------------------- (3) Chen and Lin (1991), Table 1: 32,768 runs
GA = {16: [1,2,3,4,5,6,7], 17: [1,2,3,4,8,9,10], 18: [1,2,5,6,8,9,11], 19: [1,3,5,7,8,10,11], 20: [1,4,6,7,9,10,11],
      21: [1,2,3,4,12,13,14], 22: [1,2,5,6,12,13,15], 23: [1,3,5,7,12,14,15], 24: [1,4,6,7,13,14,15],
      25: [2,3,4,5,6,7,8,9,10,11,12,13,14,15], 26: [1,3,4,5,6,7,10,11,14,15], 27: [1,2,4,5,6,7,9,11,13,15],
      28: [1,2,3,5,6,7,8,11,12,15], 29: [1,2,3,4,6,7,9,10,13,14], 30: [1,2,3,4,5,7,8,10,12,14], 31: [1,2,3,4,5,6,8,9,12,13]}
GB = {16: [1,4,9,10,14,15], 17: [1,2,4,5,9,11,14], 18: [2,3,5,6,10,12,15], 19: [1,3,6,7,9,10,11,13,14,15], 20: [1,2,7,8,9,11,12],
      21: [2,3,8,9,10,12,13], 22: [3,4,9,10,11,13,14], 23: [4,5,10,11,12,14,15], 24: [1,4,5,6,9,10,11,12,13,14],
      25: [2,5,6,7,10,11,12,13,14,15], 26: [1,3,4,6,7,8,9,10,11,12,13], 27: [2,4,5,7,8,9,10,11,12,13,14],
      28: [3,5,6,8,9,10,11,12,13,14,15], 29: [1,6,7,11,12,13], 30: [2,7,8,12,13,14], 31: [3,8,9,13,14,15]}
PATTERN = {7: 155, 8: 465, 11: 5208, 12: 8680, 15: 18259, 16: 18259, 19: 8680, 20: 5208, 23: 465, 24: 155, 31: 1}

def check_chen_lin():
    def words(g): return span([(1 << (j - 1)) | sum(1 << (f - 1) for f in fs) for j, fs in g.items()])
    def pattern(W):
        u, c = np.unique(popcount(W), return_counts=True); return {int(a): int(b) for a, b in zip(u, c) if a}
    Wa, Wb = words(GA), words(GB)
    assert pattern(Wa) == PATTERN and pattern(Wb) == PATTERN            # the word length pattern stated in the paper
    printed = dict(GA); printed[23] = [1,3,5,7,12,13,15]                # generator 23 of design (a) as printed
    assert min(pattern(words(printed))) == 5                            # ... gives a word of length 5, so it is a misprint
    Ea, Eb = lipm_by_enumeration(Wa, 31), lipm_by_enumeration(Wb, 31)
    assert set(Ea) == set(Eb) and all((Ea[w] == Eb[w]).all() for w in Ea)
    off = ~np.eye(31, dtype=bool)
    assert all(len(set(Ea[w][off].tolist())) == 1 and len(set(np.diag(Ea[w]).tolist())) == 1 for w in Ea)
    def uncovered(W):
        wt = popcount(W); cov = set()
        for x in W[(wt == 7) | (wt == 8)].tolist():
            cov.update(itertools.combinations([i for i in range(31) if (x >> i) & 1], 4))
        return 31465 - len(cov)
    un = [uncovered(Wa), uncovered(Wb)]
    assert un == [0, 9765]
    print(f"[1991] Chen and Lin's two 2^(31-16) designs (32,768 runs): word length pattern as stated in the paper; the two LIPMs are identical"
          f" and constant; four-factor sets in no word of length 7 or 8: {un}, as the paper states")
    print("       (generator 23 of design (a) is taken as 1 3 5 7 12 14 15; with 12 13 15, as printed, the design would have a word of length 5)")

if __name__ == "__main__":
    check_64(); check_bent(); check_gold(); check_chen_lin()
    print("all checks passed")
