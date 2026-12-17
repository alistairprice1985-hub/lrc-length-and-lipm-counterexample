#!/usr/bin/env python3
"""Exhaustive check: the letter interaction pattern matrix (LIPM) determines every regular two-level design
with at most 32 runs, and every 64-run design with at most 15 or at least 48 factors.

Input (one set of non-zero vectors per line, written as integers):
  data/orbits_32run.txt      1,371 sets of non-zero vectors of F_2^5
  data/orbits_64run_15.txt   19,829 sets of at most 15 non-zero vectors of F_2^6

For each list the script establishes two things, and needs nothing else to be trusted.
 (1) Separation.  Among the listed sets with the same number of factors, the unordered collections of LIPM rows
     are pairwise different (for 64 runs also those of the complementary sets, which have 48 to 62 factors).
     Isomorphic designs have the same collection, so no two listed sets are isomorphic, and no two have
     equivalent LIPMs.
 (2) Completeness.  For every size n, the sum over the listed n-sets S of |GL(m,2)| / |Stab(S)| equals the number
     C(2^m - 1, n) of all n-sets.  As the listed sets lie in different orbits by (1), their orbits exhaust all
     n-sets: every set of n non-zero vectors is equivalent to exactly one listed set.
A set spanning a subspace of dimension r is a 2^r-run design, so the first list contains every regular design with
at most 32 runs.

LIPM rows are compared in an exact re-encoding.  With d_u(i) = <u, s_i> for u in F_2^m,
    sum_w M(i,j,w) y^w = 2^-m sum_u (-1)^(d_u(i)+d_u(j)) y^2 (1+y)^(n-2-e) (1-y)^e ,   e = wt(d_u) - d_u(i) - d_u(j),
and the polynomials on the right are linearly independent for e = 0..n-2.  So M(i,j,.) and the signed histogram
of e determine each other (likewise for one factor), and the script compares the histograms.

Stabilisers are computed with Bliss (through python-igraph) as the automorphism group of the graph on the points
and the non-zero linear functionals of F_2^m, with an edge when <u, p> = 1 and the points of S marked; its
automorphisms that respect the marking are exactly the elements of GL(m,2) fixing S.

Two further lists are checked in a different way (third version of the note):
  data/caps_64run.txt        538 sets of non-zero vectors of F_2^6 with no three vectors summing to zero
                             (all regular designs of resolution at least IV with at most 64 runs)
  data/sidon_256run.txt      99 sets of non-zero vectors of F_2^8 with no three and no four vectors summing to zero
                             (all regular designs of resolution at least V with at most 256 runs)
For these the script checks (1) as above and
 (3) Closure.  Every extension of a listed set by one further vector that keeps the defining property is isomorphic
     to a listed set.  The isomorphism is established by Bliss: two designs are isomorphic exactly when their dual
     codes differ by a permutation of coordinates, that is, when the bipartite graphs 'factors against non-zero
     words of the dual code' are isomorphic.  As each list contains a one-vector set, every set with the property
     is isomorphic to a listed set, by induction on its size.

Needs numpy and python-igraph (0.10 or later).  Run:  python3 lipm_small_designs.py     (about two minutes)
"""
import collections, hashlib, itertools, math, os, sys, time
import numpy as np
import igraph

HERE = os.path.dirname(os.path.abspath(__file__))

def parity_table(m):
    a = np.arange(1 << m, dtype=np.int64); p = np.zeros(1 << m, dtype=np.int64)
    for b in range(m): p ^= (a >> b) & 1
    return p

def lipm_rows(S, m, par):
    """hash of the unordered collection of LIPM rows (diagonal rows and off-diagonal rows) of the design S"""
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

def rank(S):
    piv = {}
    for v in S:
        while v:
            p = v.bit_length() - 1
            if p in piv: v ^= piv[p]
            else: piv[p] = v; break
    return len(piv)

def check(path, m, with_complements):
    t0 = time.time(); N = (1 << m) - 1; par = parity_table(m)
    order = 1
    for i in range(m): order *= (1 << m) - (1 << i)                      # |GL(m,2)|
    graph = igraph.Graph(n=2 * N, edges=[(p - 1, N + u - 1) for p in range(1, N + 1) for u in range(1, N + 1) if par[p & u]])
    sets = [[int(t) for t in line.split()] for line in open(path) if line.strip()]
    mass = collections.Counter(); seen = collections.defaultdict(set); count = collections.Counter(); runs = collections.Counter()
    everything = set(range(1, N + 1))
    for S in sets:
        n = len(S); assert len(set(S)) == n and all(1 <= v <= N for v in S)
        colour = [0] * N + [2] * N
        for v in S: colour[v - 1] = 1
        stab = int(graph.count_automorphisms(color=colour)); assert order % stab == 0
        mass[n] += order // stab; runs[1 << rank(S)] += 1
        for T in ([S, sorted(everything - set(S))] if with_complements else [S]):
            if len(T) >= 2:
                sig = lipm_rows(T, m, par); assert sig not in seen[len(T)], "two listed designs share an LIPM"
                seen[len(T)].add(sig)
            count[len(T)] += 1
    sizes = sorted(mass)
    assert all(mass[n] == math.comb(N, n) for n in sizes), "the list is not a complete set of orbit representatives"
    assert all(len(seen[n]) == count[n] for n in seen)
    print(f"{os.path.basename(path)}: {len(sets)} sets of {sizes[0]} to {sizes[-1]} non-zero vectors of F_2^{m}; for every size the orbit lengths"
          f" add up to the binomial coefficient, so the list is complete; LIPMs pairwise inequivalent"
          f"{' (also for the complementary sets)' if with_complements else ''}.  [{time.time() - t0:.0f} s]")
    return runs

def check_closed(path, m, four):
    """lists of sets with no three (and, if four is set, no four) vectors summing to zero: separation and closure"""
    t0 = time.time(); N = (1 << m) - 1; par = parity_table(m)
    sets = [sorted(int(t) for t in line.split()) for line in open(path) if line.strip()]
    def code_graph(S):
        n = len(S); X = par[np.arange(1 << m, dtype=np.int64)[:, None] & np.asarray(S, dtype=np.int64)[None, :]]
        words = sorted({tuple(row) for row in X.tolist()} - {(0,) * n})
        return igraph.Graph(n=n + len(words), edges=[(i, n + k) for k, w in enumerate(words) for i in range(n) if w[i]]), [0] * n + [1] * len(words)
    def isomorphic(S, T):
        gS, cS = code_graph(S); gT, cT = code_graph(T)
        return gS.vcount() == gT.vcount() and gS.ecount() == gT.ecount() and gS.isomorphic_bliss(gT, color1=cS, color2=cT)
    def forbidden(S):
        f = set(S) | {a ^ b for a, b in itertools.combinations(S, 2)}
        return f | {a ^ b ^ c for a, b, c in itertools.combinations(S, 3)} if four else f
    def valid(S):
        return (len(set(S)) == len(S) and all(1 <= v <= N for v in S)
                and not any(a ^ b ^ c == 0 for a, b, c in itertools.combinations(S, 3))
                and not (four and any(a ^ b ^ c ^ d == 0 for a, b, c, d in itertools.combinations(S, 4))))
    def sig(S): return lipm_rows(S, m, par) if len(S) >= 2 else "one vector"
    by = collections.defaultdict(dict)
    for S in sets:
        assert valid(S); h = sig(S); assert h not in by[len(S)], "two listed designs share an LIPM"; by[len(S)][h] = S
    assert len(by[1]) == 1
    extensions = tests = 0
    for S in sets:
        f = forbidden(S)
        for p in range(1, N + 1):
            if p not in f:
                T = sorted(S + [p]); extensions += 1; h = sig(T)
                assert h in by.get(len(T), {}), "an extension is not represented in the list"
                if by[len(T)][h] != T:
                    assert isomorphic(T, by[len(T)][h]), "equal LIPM rows, not isomorphic"
                    tests += 1
    print(f"{os.path.basename(path)}: {len(sets)} sets of 1 to {max(by)} non-zero vectors of F_2^{m}; each of the {extensions} admissible one-vector"
          f" extensions is isomorphic to a listed set ({tests} isomorphism tests), so the list is complete; LIPMs pairwise inequivalent."
          f"  [{time.time() - t0:.0f} s]")

if __name__ == "__main__":
    runs = check(os.path.join(HERE, "data", "orbits_32run.txt"), 5, False)
    print("   regular designs by number of runs:", dict(sorted(runs.items())))
    check(os.path.join(HERE, "data", "orbits_64run_15.txt"), 6, True)
    check_closed(os.path.join(HERE, "data", "caps_64run.txt"), 6, False)
    check_closed(os.path.join(HERE, "data", "sidon_256run.txt"), 8, True)
    print("all checks passed")
