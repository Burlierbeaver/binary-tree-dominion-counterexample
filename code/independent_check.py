#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Independent verification script for the note

    J. Laclair, "A Counterexample to a Leaf-Deletion Bound for Minimum Dominating
    Sets of Complete Binary Trees" (2026).

This script was written separately from verify_theorem11.py and shares no code
with it. It recomputes the key values by two different methods:

  1. Brute force: enumerate vertex subsets in order of size and keep every
     dominating set of the least size (small trees only).
  2. Domination polynomial: compute D(T; x) = sum_k d_k x^k, where d_k is the
     number of dominating sets of size k, by a polynomial-valued tree recursion.
     Then gamma(T) is the least k with d_k > 0 and zeta(T) = d_gamma.

It also tests the step of the published proof of Theorem 11 (arXiv:2601.03485v1)
asserting that the set pi(D) dominates T_h (Section 5 of the note).

Usage
-----
    python3 independent_check.py > ../results/independent_check.txt

Requires Python 3.8 or later; standard library only. Runtime is 1-2 minutes.
"""

import itertools


# ---------------------------------------------------------------------------
# Trees
# ---------------------------------------------------------------------------

def cbt(h):
    """Complete binary tree T_h: vertices 0..2^(h+1)-2, children of i are 2i+1, 2i+2."""
    n = 2 ** (h + 1) - 1
    adj = {i: [] for i in range(n)}
    for i in range(1, n):
        p = (i - 1) // 2
        adj[i].append(p)
        adj[p].append(i)
    return adj


def delete(adj, X):
    """Induced subgraph on V \\ X."""
    return {v: [w for w in adj[v] if w not in X] for v in adj if v not in X}


# ---------------------------------------------------------------------------
# Method 1: brute force
# ---------------------------------------------------------------------------

def brute(adj):
    """Return (gamma, list of all minimum dominating sets) by exhaustive search."""
    V = sorted(adj)
    closed = {v: set(adj[v]) | {v} for v in V}
    for k in range(1, len(V) + 1):
        sets = [S for S in itertools.combinations(V, k)
                if set().union(*(closed[v] for v in S)) == set(V)]
        if sets:
            return k, sets


# ---------------------------------------------------------------------------
# Method 2: domination polynomial (coefficient lists, index = set size)
# ---------------------------------------------------------------------------

def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, x in enumerate(b):
        r[i] += x
    return r


def psub(a, b):
    return padd(a, [-y for y in b])


def dompoly(adj, root=0):
    """Return (gamma, zeta) from the domination polynomial of a tree.

    For each vertex v three polynomials are kept, counting sets in the subtree of v
    that dominate every vertex of the subtree except possibly v:
      IN    v is in the set;
      OUTD  v is not in the set and is dominated by a child in the set;
      OUTU  v is not in the set and has no child in the set.
    """
    parent = {root: None}
    order = [root]
    for v in order:
        for w in adj[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    P = {}
    for v in reversed(order):
        IN, NOTIN_ALL, NOTIN_NONE = [0, 1], [1], [1]
        for w in (w for w in adj[v] if w != parent[v]):
            i, d, u = P[w]
            IN = pmul(IN, padd(padd(i, d), u))        # v dominates an undominated child
            NOTIN_ALL = pmul(NOTIN_ALL, padd(i, d))    # each child dominated in its subtree
            NOTIN_NONE = pmul(NOTIN_NONE, d)           # ... and no child in the set
        P[v] = (IN, psub(NOTIN_ALL, NOTIN_NONE), NOTIN_NONE)
    i, d, _ = P[root]
    poly = padd(i, d)
    g = next(k for k, c in enumerate(poly) if c)
    return g, poly[g]


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def main():
    out = []

    # Smallest counterexample (Theorem 3.1 of the note), by brute force.
    adj = cbt(2)
    X = {3, 4}
    g0, S0 = brute(adj)
    g1, S1 = brute(delete(adj, X))
    out.append(f"T_2 (vertices 0..6, children of i are 2i+1,2i+2): gamma={g0}, minimum dominating sets={S0}")
    out.append(f"T_2 - {{3,4}}: gamma={g1}, minimum dominating sets={S1}")

    # h = 4, one sibling pair, by brute force.
    adj = cbt(4)
    X = {15, 16}
    g0, S0 = brute(adj)
    g1, S1 = brute(delete(adj, X))
    out.append(f"brute force h=4: gamma(T_4)={g0}, zeta(T_4)={len(S0)}; gamma(T_4-{{15,16}})={g1}, zeta={len(S1)}")

    # Table 1 of the note for 2 <= h <= 10, by the domination polynomial.
    for h in range(2, 11):
        adj = cbt(h)
        g, z = dompoly(adj)
        first = 2 ** h - 1
        g1, z1 = dompoly(delete(adj, {first, first + 1}))
        out.append(f"poly h={h}: gamma(T_h)={g} zeta(T_h)={z} | one sibling pair: gamma={g1} zeta={z1} | "
                   f"bound 2^0*zeta(T_h)={z} | {'VIOLATED' if z1 > z else 'holds'}")

    # Theorem 4.3 of the note: separated sibling pairs, h = 9, 10.
    for h in (9, 10):
        adj = cbt(h)
        g, z = dompoly(adj)
        for k in (1, 2):
            if k > 2 ** (h - 9):
                continue
            X = set()
            for u in range(2 ** (h - 9) - 1, 2 ** (h - 9) - 1 + k):
                v = u
                for _ in range(8):
                    v = 2 * v + 1
                X |= {2 * v + 1, 2 * v + 2}
            g1, z1 = dompoly(delete(adj, X))
            out.append(f"poly h={h}, {k} sibling pair(s) in distinct height-9 subtrees: "
                       f"gamma={g1} (T_h: {g}), zeta={z1} = {z1 // z} x zeta(T_h)")

    # Section 5 of the note: the step "pi(D) dominates T_h" in the published proof.
    for h in (2, 3):
        adj = cbt(h)
        L = set(range(2 ** h - 1, 2 ** (h + 1) - 1))
        closed = {v: set(adj[v]) | {v} for v in adj}
        bad = total = 0
        for k in range(len(L)):
            for X in itertools.combinations(sorted(L), k):
                _, sets = brute(delete(adj, set(X)))
                for D in sets:
                    total += 1
                    image = {(u - 1) // 2 if u in L else u for u in D}
                    if set().union(*(closed[v] for v in image)) != set(adj):
                        bad += 1
        out.append(f"pi-step h={h}: over all X != L_h and all gamma-sets D of T_h-X, "
                   f"pi(D) fails to dominate T_h in {bad} of {total} pairs")

    print("\n".join(out))


if __name__ == "__main__":
    main()
