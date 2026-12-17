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

Needs numpy and python-igraph (0.10 or later).  Run:  python3 lipm_small_designs.py     (about five minutes)
"""
import collections, hashlib, math, os, sys, time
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

if __name__ == "__main__":
    runs = check(os.path.join(HERE, "data", "orbits_32run.txt"), 5, False)
    print("   regular designs by number of runs:", dict(sorted(runs.items())))
    check(os.path.join(HERE, "data", "orbits_64run_15.txt"), 6, True)
    print("all checks passed")
