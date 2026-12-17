#!/usr/bin/env python3
"""Further checks for the note on the letter interaction pattern matrix (LIPM), third version.

 (1) Cayley graphs.  For a design S (n distinct non-zero vectors of F_2^m) let X_S be the graph on F_2^m in which
     x, y are joined when x + y is in S.  The script checks, exactly, the identity behind the 'graph form' of the
     LIPM (walk counts from 0 to x versus numbers of j-subsets of S with sum x), an explicit isomorphism PHI between
     the graphs of the two 64-run designs A and B (it fixes 0 and is not linear), and that the bijection of factors
     induced by PHI carries the LIPM of A to the LIPM of B.  It also checks that design A consists, in suitable
     coordinates, of all vectors of weight 1, 2, 5 and 6, and that the graphs of the four 128-run designs of the note
     fall into three isomorphism classes (PHI, and the ranks 8, 8, 12, 14 of their incidence matrices over GF(2)).
 (2) The eigenvalue check of Lin and Sitter (2008), as described in C. Lin's 2004 project: for q = 3..6 let W_q be
     the 0/1 matrix (words of length q) x (factors).  For each of the 15 non-empty sets L of lengths the matrices
     Z_L = sum of W_q' W_q are compared: Z_L(B) is Z_L(A) with rows and columns permuted, so all spectra agree.
 (3) Every resolution.  For a code C let C(r,e) = {(c repeated r times, parity of c repeated e times)}.  For the
     two 64-run designs the LIPMs of C(r,e) are computed for every resolution R = 3..20 other than 5 and matched
     by an explicit permutation; the hypotheses of the non-isomorphism argument are checked.
 (4) The persistence diagrams of Fontana and Guerra (2024): two non-isomorphic regular 32-run designs with 10
     factors whose diagrams coincide (zero-length pairs included), a 16-run pair for the usual convention that
     drops zero-length pairs, the formula for the diagram in terms of the rank function on all 206 regular designs
     with at most 32 runs and 2 to 11 factors, and a search over the other codings of the smallest designs.
 (5) The delete-one-factor conjecture of Block and Mee (2005): no two different designs with the same numbers of
     runs and factors have the same collection of delete-one-factor designs, for every design with at most 32
     runs and every 64-run design with at most 15 factors (uses data/orbits_32run.txt, data/orbits_64run_15.txt).
 (6) Two 128-run designs of resolution IV with 18 factors whose LIPMs have the same collection of rows but are not
     equivalent (so sorted rows cannot replace the comparison of LIPMs up to relabelling).

Needs numpy only; if GUDHI is installed, (4) is cross-checked with it.  Uses lipm_small_counterexamples.py from
the same folder.  Run:  python3 lipm_further_checks.py        (a few minutes, under 1 GB of memory)
"""
import collections, hashlib, itertools, math, os, sys, time
from fractions import Fraction
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from lipm_small_counterexamples import parity_table, dual_words, lipm, code_basis, span, popcount, flats3, bent_designs, P64

def rank(S):
    piv = {}
    for v in S:
        v = int(v)
        while v:
            p = v.bit_length() - 1
            if p in piv: v ^= piv[p]
            else: piv[p] = v; break
    return len(piv)

def designs_64():
    """the two 64-run designs of the note; x is the integer with bit i-1 equal to x_i; factors in increasing order"""
    xs = np.arange(64); x1, x2, x3, x4, x5, x6 = [(xs >> i) & 1 for i in range(6)]
    SA = [int(x) for x in np.nonzero(x1*x2 ^ x3*x4 ^ x5*x6)[0]]
    SB = [int(x) for x in np.nonzero(x1*x2*x3 ^ x1*x4 ^ x2*x5 ^ x3*x6)[0]]
    return SA, SB

# ---------------------------------------------------------------- (1) Cayley graphs
PHI = [0, 1, 6, 55, 2, 35, 12, 29, 5, 20, 59, 26, 47, 30, 25, 24, 3, 34, 61, 44, 33, 32, 23, 38, 62, 15, 56, 57, 52, 37, 58, 27,
       4, 21, 10, 43, 14, 63, 8, 9, 17, 16, 39, 22, 51, 18, 13, 28, 31, 46, 41, 40, 53, 36, 11, 42, 50, 19, 60, 45, 48, 49, 54, 7]
K8_IMAGES = [3, 13, 30, 46, 50, 53]          # images of the six unit vectors under a linear map onto design A

def series_mul(a, b, K):
    out = [Fraction(0)] * (K + 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b[:K + 1 - i]):
                if y: out[i + j] += x * y
    return out

def walk_identity(S, m):
    """checks  sum_k W_k(x) t^k / k!  =  sum_j E_x(j) cosh(t)^(n-j) sinh(t)^j  up to degree n, where W_k(x) is the number of
       walks of length k from 0 to x in the graph of S and E_x(j) the number of j-subsets of S with sum x"""
    n, N = len(S), 1 << m
    sums = np.zeros(1, dtype=np.int64); size = np.zeros(1, dtype=np.int64)
    for s in S: sums = np.concatenate([sums, sums ^ s]); size = np.concatenate([size, size + 1])
    E = np.zeros((N, n + 1), dtype=np.int64); np.add.at(E, (sums, size), 1)
    K = n
    cosh = [Fraction(1, math.factorial(k)) if k % 2 == 0 else Fraction(0) for k in range(K + 1)]
    sinh = [Fraction(1, math.factorial(k)) if k % 2 == 1 else Fraction(0) for k in range(K + 1)]
    one = [Fraction(1)] + [Fraction(0)] * K
    cp, sp = [one], [one]
    for _ in range(n): cp.append(series_mul(cp[-1], cosh, K)); sp.append(series_mul(sp[-1], sinh, K))
    basis = [series_mul(cp[n - j], sp[j], K) for j in range(n + 1)]
    walks = [[1 if x == 0 else 0 for x in range(N)]]
    for _ in range(K): walks.append([sum(walks[-1][x ^ s] for s in S) for x in range(N)])
    for x in range(N):
        for k in range(K + 1):
            assert walks[k][x] == math.factorial(k) * sum(int(E[x, j]) * basis[j][k] for j in range(n + 1))
    # consequently the two labellings of the vertices induce the same partition
    a = collections.defaultdict(set); b = collections.defaultdict(set)
    for x in range(N): a[tuple(E[x].tolist())].add(x); b[tuple(w[x] for w in walks)].add(x)
    assert sorted(map(sorted, a.values())) == sorted(map(sorted, b.values()))

def check_cayley():
    rng = np.random.default_rng(2026)
    for m, n in ((4, 7), (5, 9), (5, 12)):
        walk_identity(sorted(rng.choice(np.arange(1, 1 << m), size=n, replace=False).tolist()), m)
    SA, SB = designs_64()
    T8 = [x for x in range(1, 64) if bin(x).count("1") in (1, 2, 5, 6)]
    g = lambda x: int(np.bitwise_xor.reduce([K8_IMAGES[i] for i in range(6) if x >> i & 1]))
    assert rank(K8_IMAGES) == 6 and sorted(g(x) for x in T8) == SA
    A = np.zeros((64, 64), dtype=np.int8); B = np.zeros((64, 64), dtype=np.int8)
    for x in range(64):
        for s in SA: A[x, x ^ s] = 1
        for s in SB: B[x, x ^ s] = 1
    assert sorted(PHI) == list(range(64)) and PHI[0] == 0 and np.array_equal(B[np.ix_(PHI, PHI)], A)
    assert any(PHI[x ^ y] != PHI[x] ^ PHI[y] for x in range(64) for y in range(64))
    MA, MB = lipm(SA, 6), lipm(SB, 6); pos = {s: i for i, s in enumerate(SB)}; perm = [pos[PHI[s]] for s in SA]
    assert sorted(perm) == list(range(28)) and all(MA[i][j] == MB[perm[i]][perm[j]] for i in range(28) for j in range(28))
    assert (A.astype(np.int64) @ A == 12 * (1 - np.eye(64, dtype=np.int64)) + 28 * np.eye(64, dtype=np.int64)).all()
    # The 128-run designs of the note have the factors (1, x), f(x) = 1, for four bent functions f.  Their graphs are bipartite
    # with biadjacency matrix N[y][z] = f(y + z).  PHI is an isomorphism between the graphs of the first two functions, and the
    # ranks of N over GF(2) separate the others: three isomorphism classes of graphs, one LIPM.
    F = bent_designs(); r2 = []
    for f in F:
        assert int(f.sum()) == 28 and int(f[0]) == 0
        r2.append(rank([int("".join(str(int(f[y ^ z])) for z in range(64)), 2) for y in range(64)]))
    assert r2 == [8, 8, 12, 14]
    assert all(int(F[1][PHI[y] ^ PHI[z]]) == int(F[0][y ^ z]) for y in range(64) for z in range(64))
    print("[1] walk-count identity verified on three random designs; design A is the design of all vectors of weight 1, 2, 5, 6"
          " after a linear change of basis; PHI is an isomorphism between the graphs of A and B (strongly regular with parameters"
          " 64, 28, 12, 12), it fixes 0 and is not linear, and the bijection of factors it induces carries the LIPM of A to that of B;"
          f" ranks over GF(2) of the incidence matrices of the four 128-run designs: {r2}")

# ---------------------------------------------------------------- (2) the eigenvalue check of Lin and Sitter
def check_lin_sitter():
    SA, SB = designs_64(); Z = {}; rows = {}
    for name, S in (("A", SA), ("B", SB)):
        W = span(code_basis(S)); wt = popcount(W)
        for q in (3, 4, 5, 6):
            Wq = ((W[wt == q][:, None] >> np.arange(28, dtype=np.uint64)[None, :]) & np.uint64(1)).astype(np.int64)
            Z[name, q] = Wq.T @ Wq; rows[name, q] = len(Wq)
    assert all(rows[name, q] == c for name in "AB" for q, c in zip((3, 4, 5, 6), (56, 315, 1512, 6048)))
    worst = 0.0
    for k in range(1, 5):
        for Lq in itertools.combinations((3, 4, 5, 6), k):
            ZA = sum(Z["A", q] for q in Lq); ZB = sum(Z["B", q] for q in Lq)
            assert np.array_equal(ZA[np.ix_(P64, P64)], ZB)          # the same matrix up to one relabelling of the factors
            eA = np.linalg.eigvalsh(ZA.astype(np.float64)); eB = np.linalg.eigvalsh(ZB.astype(np.float64))
            worst = max(worst, float(np.abs(eA - eB).max()) / float(np.abs(eA).max()))
    assert worst < 1e-12
    print("[2] words of length 3, 4, 5, 6: 56, 315, 1512, 6048 in both 64-run designs; for all 15 non-empty sets of lengths the matrix"
          f" sum of W'W of design B is that of design A with rows and columns permuted (largest relative eigenvalue difference {worst:.1e})")

# ---------------------------------------------------------------- (3) every resolution
def gram_with_parity(S):
    """dict: word length w -> (n+1) x (n+1) matrix of the numbers of words of length w containing two given coordinates,
       where coordinate n is the parity of the word (1 for words of odd length)"""
    W = span(code_basis(S)); n = len(S); wt = popcount(W)
    X = np.zeros((len(W), n + 1), dtype=np.uint8)
    for i in range(n): X[:, i] = ((W >> np.uint64(i)) & np.uint64(1)).astype(np.uint8)
    X[:, n] = (wt & 1).astype(np.uint8); G = {}
    for w in np.unique(wt):
        if w:
            Y = X[wt == w].astype(np.float64); G[int(w)] = np.rint(Y.T @ Y).astype(np.int64)
    return G

def expand(G, r, e, n):
    """LIPM of C(r,e) from the matrices of gram_with_parity: dict length -> matrix; coordinates: r copies of 0..n-1, then e parity copies"""
    proj = [i for _ in range(r) for i in range(n)] + [n] * e; out = {}
    for w, M in G.items():
        L = r * w + e * (w & 1); out[L] = out.get(L, 0) + M[np.ix_(proj, proj)]
    return out

def check_every_resolution():
    # the expansion rule against brute force on a small design
    rng = np.random.default_rng(7); S = sorted(rng.choice(np.arange(1, 32), size=11, replace=False).tolist())
    W = span(code_basis(S)); big = []
    for c in W.tolist():
        bits = [(c >> i) & 1 for i in range(11)]; big.append(bits * 2 + [sum(bits) & 1])
    big = np.array(big, dtype=np.int64); wl = big.sum(1); ex = expand(gram_with_parity(S), 2, 1, 11)
    assert set(ex) == set(np.unique(wl).tolist()) - {0}
    assert all(np.array_equal(ex[k], big[wl == k].T @ big[wl == k]) for k in ex)
    SA, SB = designs_64(); GA, GB = gram_with_parity(SA), gram_with_parity(SB); done = []
    for R in range(3, 21):
        if R == 5: continue
        r = -(-R // 4); e = R - 3 * r; assert 0 <= e <= r
        LA, LB = expand(GA, r, e, 28), expand(GB, r, e, 28)
        perm = [a * 28 + P64[i] for a in range(r) for i in range(28)] + [28 * r + b for b in range(e)]
        assert min(LA) == min(LB) == R and set(LA) == set(LB)
        assert all(np.array_equal(LA[k][np.ix_(perm, perm)], LB[k]) for k in LA)
        done.append((R, 28 * r + e))
    # hypotheses of the non-isomorphism argument: the 28 coordinates and the parity are pairwise different functionals on C,
    # i.e. the dual code has no word of weight 2 or 27; and the extended codes are inequivalent (needed when e = r)
    for S in (SA, SB):
        dw = collections.Counter(dual_words(S, 6).sum(1).tolist()); assert dw == {0: 1, 12: 28, 16: 35}
    fl = [flats3(SA + [0]), flats3(SB + [0])]; assert fl == [0, 8]
    print("[3] repetition-with-parity designs from the two 64-run designs: LIPMs matched by an explicit permutation for resolutions "
          + ", ".join(f"{R} ({n} factors)" for R, n in done) + f"; three-dimensional affine subspaces inside the factors and 0: {fl}")

# ---------------------------------------------------------------- (4) persistence diagrams of Fontana and Guerra
def fg_pairs(runs, n):
    """all persistence pairs (dimension, birth, death), zero-length pairs included, death None for essential classes, of the
       filtration that gives the face alpha of the simplex on the n factors the value 1 - (fraction of runs equal to 1 on alpha)"""
    N = len(runs); runs = np.asarray(runs, dtype=np.int64); masks = list(range(1, 1 << n))
    val = [Fraction(N - int(((runs & a) == a).sum()), N) for a in masks]; dim = [bin(a).count("1") - 1 for a in masks]
    order = sorted(range(len(masks)), key=lambda i: (val[i], dim[i], masks[i])); pos = {masks[i]: k for k, i in enumerate(order)}
    low_to_col, paired, out, cols = {}, set(), [], []
    for k, i in enumerate(order):
        a, c = masks[i], 0
        if dim[i] > 0:
            b = a
            while b:
                bit = b & -b; b ^= bit; c ^= 1 << pos[a ^ bit]
        while c:
            low = c.bit_length() - 1
            if low in low_to_col: c ^= cols[low_to_col[low]]
            else: break
        cols.append(c)
        if c:
            low = c.bit_length() - 1; low_to_col[low] = k; paired.update((low, k)); out.append((dim[order[low]], val[order[low]], val[i]))
    out += [(dim[i], val[i], None) for k, i in enumerate(order) if k not in paired]
    return sorted(out, key=lambda t: (t[0], t[1], t[2] if t[2] is not None else 2))

def runs_all_ones(S, m):
    """the 2^m runs of the regular fraction with columns S, coded so that it contains the run (1,...,1)"""
    X = 1 - dual_words(S, m)
    return (X * (1 << np.arange(len(S), dtype=np.int64))[None, :]).sum(1).tolist()

def predicted(S):
    """off-diagonal diagram from the rank function: (r-1, 1-2^-r, 1-2^-(r+1)) with multiplicity |w_0+...+w_r|, r = 1..rank-1,
       where w_k = sum over subsets of rank k of (-1)^size, and one essential class"""
    n = len(S); w = collections.Counter()
    for a in range(1 << n): w[rank([S[i] for i in range(n) if a >> i & 1])] += (-1) ** bin(a).count("1")
    out, tot = collections.Counter({(0, Fraction(1, 2), None): 1}), w[0]
    for k in range(1, rank(S)):
        tot += w[k]
        if tot: out[(k - 1, Fraction(2 ** k - 1, 2 ** k), Fraction(2 ** (k + 1) - 1, 2 ** (k + 1)))] = abs(tot)
    return out

def letter_pattern(S):
    W = span(code_basis(S)); wt = popcount(W); n = len(S)
    return sorted(tuple(int(((W >> np.uint64(i)) & np.uint64(1))[wt == w].sum()) for w in range(1, n + 1)) for i in range(n))

def check_fontana_guerra():
    off = lambda d: collections.Counter(t for t in d if t[1] != t[2])
    S1, S2 = [1, 2, 3, 4, 5, 8, 9, 14, 16, 18], [1, 2, 3, 4, 5, 8, 10, 12, 16, 22]          # 32 runs, 10 factors
    d1, d2 = fg_pairs(runs_all_ones(S1, 5), 10), fg_pairs(runs_all_ones(S2, 5), 10)
    assert rank(S1) == rank(S2) == 5 and d1 == d2 and len(d1) == 512 and letter_pattern(S1) != letter_pattern(S2)
    assert off(d1) == predicted(S1) == predicted(S2)
    T1, T2 = [1, 2, 3, 4, 5, 8], [1, 2, 3, 4, 8, 12]                                        # 16 runs, 6 factors
    e1, e2 = fg_pairs(runs_all_ones(T1, 4), 6), fg_pairs(runs_all_ones(T2, 4), 6)
    assert off(e1) == off(e2) == predicted(T1) and e1 != e2 and letter_pattern(T1) != letter_pattern(T2)
    # all regular designs with at most 32 runs and at most 11 factors, in the coding with the run (1,...,1): the formula, and
    # every coincidence of full diagrams among non-isomorphic designs with the same numbers of runs and factors
    sets = [[int(t) for t in line.split()] for line in open(os.path.join(HERE, "data", "orbits_32run.txt"))]
    groups = collections.defaultdict(list); tested = 0
    for S in sets:
        if 2 <= len(S) <= 11:
            d = fg_pairs(runs_all_ones(S, 5), len(S)); assert off(d) == predicted(S); tested += 1
            groups[(len(S), rank(S), tuple(d))].append(S)
    assert sorted(g for g in groups.values() if len(g) > 1) == [[S1, S2], [S1 + [29], S2 + [27]]]
    # every coding of the levels, for the designs with at most 16 runs and at most 10 factors and with 32 runs and at most
    # 9 factors: two non-isomorphic designs never share a full diagram
    codings = collections.defaultdict(lambda: collections.defaultdict(set)); ncod = 0
    for idx, S in enumerate(sets):
        n, r = len(S), rank(S)
        if n >= 2 and ((r <= 4 and n <= 10) or (r == 5 and n <= 9)):
            base = (dual_words(S, 5) * (1 << np.arange(n, dtype=np.int64))[None, :]).sum(1).tolist(); seen = set()
            for c in range(1 << n):
                fr = frozenset(x ^ c for x in base)
                if fr not in seen:
                    seen.add(fr); ncod += 1; codings[(n, r)][tuple(fg_pairs(sorted(fr), n))].add(idx)
    assert all(len(v) == 1 for dd in codings.values() for v in dd.values())
    extra = ""
    try:
        import gudhi
        def with_gudhi(S, m, min_persistence):
            n = len(S); runs = runs_all_ones(S, m); st = gudhi.SimplexTree()
            for a in range(1, 1 << n):
                st.insert([i for i in range(n) if a >> i & 1], filtration=1.0 - sum(1 for x in runs if x & a == a) / len(runs))
            return sorted((d, b, e) for d, (b, e) in st.persistence(homology_coeff_field=2, min_persistence=min_persistence))
        assert with_gudhi(S1, 5, 0.0) == with_gudhi(S2, 5, 0.0) and with_gudhi(S1, 5, -1.0) == with_gudhi(S2, 5, -1.0)
        assert with_gudhi(T1, 4, 0.0) == with_gudhi(T2, 4, 0.0)
        extra = "; confirmed with GUDHI " + gudhi.__version__
    except ImportError:
        extra = "; GUDHI not installed, cross-check skipped"
    mult = [v for k, v in sorted(off(d1).items(), key=lambda kv: kv[0][0]) if k[2] is not None]
    print(f"[4] two non-isomorphic 32-run designs with 10 factors have the same 512 persistence pairs (off-diagonal multiplicities {mult}"
          f" in dimensions 0..3); two 16-run designs with 6 factors agree off the diagonal only; formula checked on {tested} designs, among"
          f" which that pair and one 11-factor pair are the only coincidences; no coincidence among {ncod} other codings of small designs{extra}")

# ---------------------------------------------------------------- (5) delete-one-factor designs
def lipm_rows(S, m, par):
    """hash of the unordered collection of LIPM rows of the design S (as in lipm_small_designs.py, where it is shown to
       separate all sets in the two data files with the same number of factors)"""
    S = np.asarray(S, dtype=np.int64); n = len(S)
    X = par[np.arange(1 << m, dtype=np.int64)[:, None] & S[None, :]]; wt = X.sum(1); sg = 1 - 2 * X
    one = sorted(tuple(np.rint(np.bincount(wt - X[:, i], weights=sg[:, i], minlength=n + 1)).astype(np.int64).tolist()) for i in range(n))
    two = []; col = np.arange(n, dtype=np.int64)[None, :]
    for i in range(n - 1):
        e = wt[:, None] - X[:, [i]] - X; e[:, i] = 0
        h = np.rint(np.bincount((e + (n + 1) * col).ravel(), weights=(sg[:, [i]] * sg).ravel(), minlength=(n + 1) * n)).astype(np.int64).reshape(n, n + 1)
        two += [tuple(h[j].tolist()) for j in range(i + 1, n)]
    two.sort()
    return hashlib.sha256(repr((n, one, two)).encode()).hexdigest()

def check_decks():
    msgs = []
    for name, m in (("orbits_32run.txt", 5), ("orbits_64run_15.txt", 6)):
        par = parity_table(m); groups = collections.defaultdict(list); cache = {}; count = 0
        def sig(T):
            key = tuple(T)
            if key not in cache: cache[key] = lipm_rows(T, m, par)
            return cache[key]
        for line in open(os.path.join(HERE, "data", name)):
            S = [int(t) for t in line.split()]
            if len(S) >= 3:
                deck = tuple(sorted(sig([s for s in S if s != a]) for a in S)); groups[(len(S), rank(S), deck)].append(S); count += 1
        assert all(len(g) == 1 for g in groups.values()), "two designs with the same numbers of runs and factors share a deck"
        msgs.append(f"{count} sets from {name}")
    # the two 64-run pairs of the note: the collections differ already in their LIPMs
    SA, SB = designs_64(); par = parity_table(6); every = set(range(1, 64))
    for P, Q in ((SA, SB), (sorted(every - set(SA)), sorted(every - set(SB)))):
        assert sorted(lipm_rows([s for s in P if s != a], 6, par) for a in P) != sorted(lipm_rows([s for s in Q if s != a], 6, par) for a in Q)
    print("[5] delete-one-factor collections are pairwise different among designs with the same numbers of runs and factors: " + "; ".join(msgs)
          + "; they also differ for the two 64-run pairs of the note")

# ---------------------------------------------------------------- (6) equal rows, inequivalent LIPMs
def check_rows_are_not_enough():
    """two 128-run designs of resolution IV with 18 factors: the same collection of LIPM rows, inequivalent LIPMs"""
    SA18 = [1, 2, 4, 7, 8, 11, 16, 21, 25, 32, 38, 56, 64, 74, 87, 103, 104, 115]
    SB18 = [1, 2, 4, 7, 8, 11, 16, 21, 32, 38, 64, 73, 81, 94, 98, 110, 112, 122]
    par = parity_table(7); comps = []
    assert rank(SA18) == rank(SB18) == 7 and lipm_rows(SA18, 7, par) == lipm_rows(SB18, 7, par)
    for S in (SA18, SB18):
        M = lipm(S, 7); n = 18
        assert len({M[i][i] for i in range(n)}) == 1 and M[0][0][4] > 0 and not any(M[0][0][1:4])       # resolution IV
        cnt = collections.Counter(M[i][j] for i in range(n) for j in range(i + 1, n)); assert sorted(cnt.values()) == [18, 135]
        rare = min(cnt, key=cnt.get); adj = [[j for j in range(n) if j != i and M[i][j] == rare] for i in range(n)]
        assert all(len(a) == 2 for a in adj)
        seen, sizes = set(), []
        for i in range(n):
            if i not in seen:
                comp, stack = set(), [i]
                while stack:
                    v = stack.pop()
                    if v not in comp: comp.add(v); stack.extend(adj[v])
                seen |= comp; sizes.append(len(comp))
        comps.append(sorted(sizes))
    assert comps == [[6, 6, 6], [3, 3, 3, 3, 3, 3]]
    print("[6] two 128-run designs of resolution IV with 18 factors have the same collection of LIPM rows; in each the off-diagonal entries"
          f" take two values and the rarer one forms cycles of lengths {comps[0]} and {comps[1]}, so the LIPMs are not equivalent")

if __name__ == "__main__":
    t0 = time.time()
    check_cayley(); check_lin_sitter(); check_every_resolution(); check_fontana_guerra(); check_decks(); check_rows_are_not_enough()
    print(f"all checks passed  [{time.time() - t0:.0f} s]")
