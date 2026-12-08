#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""Primary verification script for the note

    J. Laclair, "A Counterexample to a Leaf-Deletion Bound for Minimum Dominating
    Sets of Complete Binary Trees" (2026),

which concerns Theorem 11 of J. Allagan, E. Gray, J. Sawyer and G. Morgan,
"Four dominion growth regimes in trees: forcing, Fibonacci enumeration,
periodicity, and stability", arXiv:2601.03485v1.

Method
------
Exact dynamic programming over a rooted tree (Section 2 of the note). For each
vertex v the program stores three pairs (minimum size, number of sets attaining
it) over vertex sets D of the subtree T_v that dominate every vertex of T_v
except possibly v:

    state 0:  v in D
    state 1:  v not in D, and some child of v lies in D
    state 2:  v not in D, and no child of v lies in D

All arithmetic uses Python integers, so every count is exact.

Output
------
Sections 0-6 of the output are referred to by number in the note. The complete
output is stored in ../results/verify_theorem11.txt.

Usage
-----
    python3 verify_theorem11.py > ../results/verify_theorem11.txt

Requires Python 3.8 or later; standard library only. Runtime is about 10 s.
"""

import itertools
from collections import Counter

INF = float("inf")


# ---------------------------------------------------------------------------
# The (min, +) / (count, *) semiring of Section 2
# ---------------------------------------------------------------------------

def best(*pairs):
    """Semiring sum: keep the least size and add the counts that attain it."""
    m = min(p[0] for p in pairs)
    if m == INF:
        return (INF, 0)
    return (m, sum(p[1] for p in pairs if p[0] == m))


def times(a, b):
    """Semiring product: add the sizes and multiply the counts."""
    if a[0] == INF or b[0] == INF:
        return (INF, 0)
    return (a[0] + b[0], a[1] * b[1])


def combine(children):
    """Return the DP triple of a vertex from the DP triples of its children."""
    state0 = (1, 1)
    for c in children:
        state0 = times(state0, best(c[0], c[1], c[2]))
    no_child_in_D = (0, 1)
    some_child_in_D = (INF, 0)
    for c in children:
        some_child_in_D = best(times(some_child_in_D, best(c[0], c[1])),
                               times(no_child_in_D, c[0]))
        no_child_in_D = times(no_child_in_D, c[1])
    return (state0, some_child_in_D, no_child_in_D)


def gamma_zeta_tree(adj, root=0):
    """Return (gamma(T), zeta(T)) for a tree given as an adjacency dictionary."""
    parent = {root: None}
    order = [root]
    for v in order:
        for w in adj[v]:
            if w != parent[v]:
                parent[w] = v
                order.append(w)
    triple = {}
    for v in reversed(order):
        triple[v] = combine([triple[w] for w in adj[v] if w != parent[v]])
    return best(triple[root][0], triple[root][1])


# ---------------------------------------------------------------------------
# Complete binary trees and leaf deletion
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


def leaves(h):
    """The leaf level L_h of T_h."""
    return list(range(2 ** h - 1, 2 ** (h + 1) - 1))


def m1(X):
    """Number of parents in L_{h-1} with exactly one child in X."""
    return sum(1 for c in Counter((x - 1) // 2 for x in X).values() if c == 1)


def path_with_pendants(n, pendants):
    """Path v_1..v_n with pendants[i] pendant vertices attached to v_{i+1}."""
    adj = {i: [] for i in range(n)}
    for i in range(n - 1):
        adj[i].append(i + 1)
        adj[i + 1].append(i)
    k = n
    for i, r in enumerate(pendants):
        for _ in range(r):
            adj[k] = [i]
            adj[i].append(k)
            k += 1
    return adj


def section(title):
    print("\n" + "=" * 78 + "\n" + title + "\n" + "=" * 78)


# ---------------------------------------------------------------------------
# Sections of the output
# ---------------------------------------------------------------------------

def section0_other_theorems():
    section("0. Other closed formulas of the paper (Theorems 3, 6, 8), checked for n <= 30")
    F = [0, 1]
    for _ in range(60):
        F.append(F[-1] + F[-2])                     # F_1 = F_2 = 1
    bad = checked = 0
    for n in range(1, 31):
        for r in range(1, 5):                        # Theorem 3, n >= 1
            checked += 1
            if gamma_zeta_tree(path_with_pendants(n, [r] * n)) != (n, 2 ** n if r == 1 else 1):
                bad += 1
                print("Thm 3 differs", n, r)
        if n == 1:
            continue
        checked += 1                                 # Theorem 6, n >= 2
        cz = 2 if n == 2 else 1 if n == 3 else 2 ** (n - 4)
        if gamma_zeta_tree(path_with_pendants(n, [0] + [1] * (n - 2) + [0])) != (max(1, n - 2), cz):
            bad += 1
            print("Thm 6 differs", n)
        k = n // 2                                   # Theorem 8, n >= 2
        checked += 2
        even = [1 if (i + 1) % 2 == 0 else 0 for i in range(n)]
        odd = [1 if (i + 1) % 2 == 1 else 0 for i in range(n)]
        if gamma_zeta_tree(path_with_pendants(n, even)) != (k, F[k + 1] if n % 2 == 0 else F[k]):
            bad += 1
            print("Thm 8 (E_n) differs", n)
        if gamma_zeta_tree(path_with_pendants(n, odd)) != (-(-n // 2), F[k + 1] if n % 2 == 0 else F[k + 3]):
            bad += 1
            print("Thm 8 (O_n) differs", n)
    print(f"{checked} instances checked (Theorem 3: 1 <= n <= 30, 1 <= r <= 4; Theorems 6, 8: 2 <= n <= 30), "
          f"{bad} disagreements (Fibonacci convention F_1 = F_2 = 1)")


def section1_theorem10():
    section("1. Values for T_h and the claim of Theorem 10 (gamma, zeta)")
    agree = 0
    for h in range(1, 17):
        g, z = gamma_zeta_tree(cbt(h))
        cg = (2 ** (h + 2) + 3) // 7
        cz = 3 if (h % 3 == 0 and h >= 3) else 1
        agree += (g, z) == (cg, cz)
        print(f"h={h:2d} gamma={g:6d} zeta={z}  Theorem 10: ({cg},{cz})  "
              f"{'agrees' if (g, z) == (cg, cz) else 'DISAGREES'}")
    print(f"Theorem 10 (h >= 1 as stated): {agree} of 16 heights agree")


def section2_exhaustive():
    section("2. Exhaustive check of Theorem 11 over ALL subsets X of L_h, h = 2, 3, 4")
    for h in (2, 3, 4):
        adj = cbt(h)
        g, z = gamma_zeta_tree(adj)
        L = leaves(h)
        total = violations = 0
        worst = (0, None)
        for k in range(len(L) + 1):
            for X in itertools.combinations(L, k):
                X = set(X)
                total += 1
                g2, z2 = gamma_zeta_tree(delete(adj, X))
                bound = 2 ** m1(X) * z
                if z2 > bound:
                    violations += 1
                    if z2 / bound > worst[0]:
                        worst = (z2 / bound, (sorted(X), g2, z2, m1(X), bound))
        print(f"h={h}: {total} subsets X, {violations} violate zeta(T_h-X) <= 2^m1(X) zeta(T_h); "
              f"worst ratio {worst[0]} at {worst[1]}")
        mx = max((gamma_zeta_tree(delete(adj, set(X)))[1], sorted(X))
                 for k in range(len(L)) for X in itertools.combinations(L, k))
        print(f"h={h}: max over X (X != L_h) of zeta(T_h-X)/zeta(T_h) = {mx[0]}/{z} = {mx[0] / z}, "
              f"attained e.g. at X={mx[1]}")


def section3_single_pair():
    section("3. One deleted sibling pair (m1(X)=0, so Theorem 11 claims zeta(T_h-X) <= zeta(T_h))")
    for h in range(2, 17):
        adj = cbt(h)
        g, z = gamma_zeta_tree(adj)
        L = leaves(h)
        g2, z2 = gamma_zeta_tree(delete(adj, {L[0], L[1]}))
        print(f"h={h:2d} gamma(T_h)={g:6d} zeta(T_h)={z} | gamma(T_h-X)={g2:6d} zeta(T_h-X)={z2:3d} | "
              f"{'VIOLATES Theorem 11' if z2 > z else 'consistent'}")


def section4_base_cases():
    section("4. Base cases of the two scaling lemmas (DP triples of rooted subtrees)")
    T = {0: combine([])}
    for m in range(1, 17):
        T[m] = combine([T[m - 1], T[m - 1]])
    D = {1: combine([])}                     # T_1 with both leaves deleted: one vertex
    for m in range(2, 17):
        D[m] = combine([D[m - 1], T[m - 1]])
    E = {1: combine([combine([])])}          # T_1 with one leaf deleted: an edge
    for m in range(2, 17):
        E[m] = combine([E[m - 1], T[m - 1]])

    def scaled(A, B, c):
        return all(A[i][0] == B[i][0] and A[i][1] == c * B[i][1] for i in range(3))

    for m in range(1, 17):
        print(f"m={m:2d} T_m={T[m]}  D_m=3*T_m: {scaled(D[m], T[m], 3)}  E_m=2*T_m: {scaled(E[m], T[m], 2)}")
    first_D = min(m for m in range(1, 17) if all(scaled(D[k], T[k], 3) for k in range(m, 17)))
    first_E = min(m for m in range(1, 17) if all(scaled(E[k], T[k], 2) for k in range(m, 17)))
    print(f"D_m = 3*T_m holds for all computed m >= {first_D}; E_m = 2*T_m holds for all computed m >= {first_E}")


def section5_separated_pairs():
    section("5. k sibling pairs in k distinct subtrees rooted at level h-9 (m1(X)=0)")
    for h in (9, 10, 11, 12):
        adj = cbt(h)
        g, z = gamma_zeta_tree(adj)
        for k in sorted({1, 2, 4, 8, 2 ** (h - 9)}):
            if k > 2 ** (h - 9):
                continue
            X = set()
            for u in range(2 ** (h - 9) - 1, 2 ** (h - 9) - 1 + k):   # vertices of L_{h-9}
                v = u
                for _ in range(8):
                    v = 2 * v + 1                                      # descend to L_{h-1}
                X |= {2 * v + 1, 2 * v + 2}
            g2, z2 = gamma_zeta_tree(delete(adj, X))
            print(f"h={h} k={k}: m1(X)={m1(X)} gamma {g}->{g2}  zeta {z}->{z2}  ratio={z2 // z} (3^k={3 ** k})")


def section6_corollary12():
    section("6. Corollary 12 (single leaf) for h = 2..16")
    for h in range(2, 17):
        adj = cbt(h)
        g, z = gamma_zeta_tree(adj)
        g2, z2 = gamma_zeta_tree(delete(adj, {leaves(h)[0]}))
        print(f"h={h:2d} gamma(T_h-l)={g2} (=gamma(T_h): {g2 == g})  zeta(T_h-l)={z2} (=2 zeta(T_h): {z2 == 2 * z})")


if __name__ == "__main__":
    section0_other_theorems()
    section1_theorem10()
    section2_exhaustive()
    section3_single_pair()
    section4_base_cases()
    section5_separated_pairs()
    section6_corollary12()
