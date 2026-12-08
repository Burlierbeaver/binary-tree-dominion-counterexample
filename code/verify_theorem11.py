"""Verification for: 'A counterexample to a leaf-deletion bound for minimum dominating sets
in complete binary trees' (comment on Allagan, Gray, Sawyer, Morgan, arXiv:2601.03485v1).

Exact dynamic programming over a rooted tree. For each vertex v the DP stores three pairs
(minimum size, number of sets attaining it) for partial dominating sets D of the subtree T_v
that dominate every vertex of T_v other than possibly v:
    state 0: v in D
    state 1: v not in D, v dominated by a child in D
    state 2: v not in D, v not dominated inside T_v (must be dominated by its parent)
All arithmetic is on Python integers (exact)."""
import itertools, sys
from collections import Counter
INF = float('inf')

def best(*pairs):
    m = min(p[0] for p in pairs)
    return (m, sum(p[1] for p in pairs if p[0] == m)) if m < INF else (INF, 0)
def times(a, b):
    return (a[0] + b[0], a[1] * b[1]) if a[0] < INF and b[0] < INF else (INF, 0)

def combine(children):
    """DP triple of a vertex from the DP triples of its children."""
    s0 = (1, 1)
    for c in children: s0 = times(s0, best(c[0], c[1], c[2]))
    none_in = (0, 1); some_in = (INF, 0)
    for c in children:
        some_in = best(times(some_in, best(c[0], c[1])), times(none_in, c[0]))
        none_in = times(none_in, c[1])
    return (s0, some_in, none_in)

def gamma_zeta_tree(adj, root=0):
    par = {root: None}; order = [root]
    for v in order:
        for w in adj[v]:
            if w != par[v]: par[w] = v; order.append(w)
    S = {}
    for v in reversed(order):
        S[v] = combine([S[w] for w in adj[v] if w != par[v]])
    return best(S[root][0], S[root][1])

def cbt(h):
    N = 2 ** (h + 1) - 1
    adj = {i: [] for i in range(N)}
    for i in range(1, N):
        p = (i - 1) // 2; adj[i].append(p); adj[p].append(i)
    return adj
def delete(adj, X): return {v: [w for w in adj[v] if w not in X] for v in adj if v not in X}
def leaves(h): return list(range(2 ** h - 1, 2 ** (h + 1) - 1))
def m1(X): return sum(1 for c in Counter((x - 1) // 2 for x in X).values() if c == 1)
def m2(X): return sum(1 for c in Counter((x - 1) // 2 for x in X).values() if c == 2)

def section(t): print("\n" + "=" * 78 + "\n" + t + "\n" + "=" * 78)

if __name__ == "__main__":

    section("0. Other closed formulas of the paper (Theorems 3, 6, 8), checked for n <= 30")
    def path_pend(n, pend):
        adj = {i: [] for i in range(n)}
        for i in range(n - 1): adj[i].append(i + 1); adj[i + 1].append(i)
        k = n
        for i, r in enumerate(pend):
            for _ in range(r): adj[k] = [i]; adj[i].append(k); k += 1
        return adj
    F = [0, 1]
    for _ in range(60): F.append(F[-1] + F[-2])
    bad = 0; checked = 0
    for n in range(1, 31):
        for r in range(1, 5):
            checked += 1
            if gamma_zeta_tree(path_pend(n, [r] * n)) != (n, 2 ** n if r == 1 else 1): bad += 1; print("Thm 3 differs", n, r)
        if n == 1: continue
        checked += 1
        cz = 2 if n == 2 else 1 if n == 3 else 2 ** (n - 4)
        if gamma_zeta_tree(path_pend(n, [0] + [1] * (n - 2) + [0])) != (max(1, n - 2), cz): bad += 1; print("Thm 6 differs", n)
        k = n // 2
        checked += 2
        if gamma_zeta_tree(path_pend(n, [1 if (i + 1) % 2 == 0 else 0 for i in range(n)])) != (k, F[k + 1] if n % 2 == 0 else F[k]): bad += 1; print("Thm 8 (E_n) differs", n)
        if gamma_zeta_tree(path_pend(n, [1 if (i + 1) % 2 == 1 else 0 for i in range(n)])) != (-(-n // 2), F[k + 1] if n % 2 == 0 else F[k + 3]): bad += 1; print("Thm 8 (O_n) differs", n)
    print(f"{checked} instances checked (Theorem 3: 1 <= n <= 30, 1 <= r <= 4; Theorems 6, 8: 2 <= n <= 30), {bad} disagreements (Fibonacci convention F_1 = F_2 = 1)")
    section("1. Values for T_h and the claim of Theorem 10 (gamma, zeta)")
    agree = 0
    for h in range(1, 17):
        g, z = gamma_zeta_tree(cbt(h))
        cg = (2 ** (h + 2) + 3) // 7; cz = 3 if (h % 3 == 0 and h >= 3) else 1
        agree += (g, z) == (cg, cz)
        print(f"h={h:2d} gamma={g:6d} zeta={z}  Theorem 10: ({cg},{cz})  {'agrees' if (g,z)==(cg,cz) else 'DISAGREES'}")
    print(f"Theorem 10 (h >= 1 as stated): {agree} of 16 heights agree")

    section("2. Exhaustive check of Theorem 11 over ALL subsets X of L_h, h = 2, 3, 4")
    for h in (2, 3, 4):
        adj = cbt(h); g, z = gamma_zeta_tree(adj); L = leaves(h)
        total = viol = 0; worst = (0, None)
        for k in range(len(L) + 1):
            for X in itertools.combinations(L, k):
                X = set(X); total += 1
                g2, z2 = gamma_zeta_tree(delete(adj, X))
                bound = 2 ** m1(X) * z
                if z2 > bound:
                    viol += 1
                    r = z2 / bound
                    if r > worst[0]: worst = (r, (sorted(X), g2, z2, m1(X), bound))
        print(f"h={h}: {total} subsets X, {viol} violate zeta(T_h-X) <= 2^m1(X) zeta(T_h); worst ratio {worst[0]} at {worst[1]}")
        mx = max((gamma_zeta_tree(delete(adj, set(X)))[1], sorted(X)) for k in range(len(L)) for X in itertools.combinations(L, k))
        print(f"h={h}: max over X (X != L_h) of zeta(T_h-X)/zeta(T_h) = {mx[0]}/{z} = {mx[0]/z}, attained e.g. at X={mx[1]}")

    section("3. One deleted sibling pair (m1(X)=0, so Theorem 11 claims zeta(T_h-X) <= zeta(T_h))")
    for h in range(2, 17):
        adj = cbt(h); g, z = gamma_zeta_tree(adj); L = leaves(h)
        g2, z2 = gamma_zeta_tree(delete(adj, {L[0], L[1]}))
        print(f"h={h:2d} gamma(T_h)={g:6d} zeta(T_h)={z} | gamma(T_h-X)={g2:6d} zeta(T_h-X)={z2:3d} | {'VIOLATES Theorem 11' if z2 > z else 'consistent'}")

    section("4. Base cases of the two scaling lemmas (DP triples of rooted subtrees)")
    T = {0: combine([])}
    for m in range(1, 17): T[m] = combine([T[m - 1], T[m - 1]])
    D = {1: combine([])}                       # T_1 minus both leaves = one vertex
    for m in range(2, 17): D[m] = combine([D[m - 1], T[m - 1]])
    E = {1: combine([combine([])])}            # T_1 minus one leaf = an edge
    for m in range(2, 17): E[m] = combine([E[m - 1], T[m - 1]])
    def scaled(A, B, c): return all(A[i][0] == B[i][0] and A[i][1] == c * B[i][1] for i in range(3))
    for m in range(1, 17):
        print(f"m={m:2d} T_m={T[m]}  D_m=3*T_m: {scaled(D[m],T[m],3)}  E_m=2*T_m: {scaled(E[m],T[m],2)}")
    first_D = min(m for m in range(1, 17) if all(scaled(D[k], T[k], 3) for k in range(m, 17)))
    first_E = min(m for m in range(1, 17) if all(scaled(E[k], T[k], 2) for k in range(m, 17)))
    print(f"D_m = 3*T_m holds for all computed m >= {first_D}; E_m = 2*T_m holds for all computed m >= {first_E}")

    section("5. k sibling pairs in k distinct subtrees rooted at level h-9 (m1(X)=0)")
    for h in (9, 10, 11, 12):
        adj = cbt(h); g, z = gamma_zeta_tree(adj)
        for k in sorted({1, 2, 4, 8, 2 ** (h - 9)}):
            if k > 2 ** (h - 9): continue
            X = set()
            for r in range(2 ** (h - 9) - 1, 2 ** (h - 9) - 1 + k):
                v = r
                for _ in range(8): v = 2 * v + 1
                X |= {2 * v + 1, 2 * v + 2}
            g2, z2 = gamma_zeta_tree(delete(adj, X))
            print(f"h={h} k={k}: m1(X)={m1(X)} gamma {g}->{g2}  zeta {z}->{z2}  ratio={z2//z} (3^k={3**k})")

    section("6. Corollary 12 (single leaf) for h = 2..16")
    for h in range(2, 17):
        adj = cbt(h); g, z = gamma_zeta_tree(adj)
        g2, z2 = gamma_zeta_tree(delete(adj, {leaves(h)[0]}))
        print(f"h={h:2d} gamma(T_h-l)={g2} (=gamma(T_h): {g2==g})  zeta(T_h-l)={z2} (=2 zeta(T_h): {z2==2*z})")
