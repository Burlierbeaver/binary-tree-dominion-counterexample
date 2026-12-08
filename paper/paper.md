---
title: "A Counterexample to a Leaf-Deletion Bound for Minimum Dominating Sets of Complete Binary Trees"
author: "Jack Laclair"
date: "December 2026"
---

## Abstract

For a graph $G$, let $\gamma(G)$ be its domination number and let $\zeta(G)$, the *dominion* of $G$, be the number of minimum dominating sets of $G$. Let $T_h$ be the complete binary tree of height $h$, and for a set $X$ of leaves of $T_h$ let $m_1(X)$ be the number of parents of leaves that lose exactly one child when $X$ is deleted. In a recent preprint, Allagan, Gray, Sawyer and Morgan state that $\zeta(T_h-X)\le 2^{m_1(X)}\,\zeta(T_h)$ for every $h\ge 2$ and every set $X$ of leaves. We show that this bound is false for every $h\ge 2$ except $h=3$. The smallest counterexample has seven vertices. Moreover, the bound fails by an unbounded factor: for every $h\ge 9$ there are sets $X$ with $m_1(X)=0$ and $\zeta(T_h-X)=3^{2^{h-9}}\zeta(T_h)$. The proofs combine an elementary scaling lemma for the standard tree dynamic program with a single finite computation. We also identify the step where the published argument breaks, and we give a proof of the corollary on single-leaf deletion that does not depend on the false bound.

**Keywords:** domination; minimum dominating set; number of minimum dominating sets; complete binary tree; counterexample.

**2020 Mathematics Subject Classification:** 05C69, 05C05, 05C30.

## 1. Introduction

A set $D$ of vertices of a graph $G$ is *dominating* if every vertex of $G$ lies in $D$ or has a neighbour in $D$. The domination number $\gamma(G)$ is the least size of a dominating set, and a dominating set of size $\gamma(G)$ is a *$\gamma$-set*. Following [1], we write $\zeta(G)$ for the number of $\gamma$-sets of $G$ and call it the *dominion* of $G$. Background on domination is in [2].

Allagan, Gray, Sawyer and Morgan [1] study how $\zeta$ behaves on several families of trees. Among other results they determine $\gamma$ and $\zeta$ for the complete binary tree $T_h$ of height $h$ (their Theorem 10), and then consider the effect of deleting leaves. Let $L_i$ denote the set of vertices of $T_h$ at distance $i$ from the root, so that $L_h$ is the set of leaves. For $X\subseteq L_h$, $T_h-X$ is the tree obtained by deleting the leaves in $X$, and

$$m_1(X)=\#\{p\in L_{h-1} : \text{exactly one child of } p \text{ lies in } X\}.$$

**Theorem 11 of [1].** *Let $h\ge 2$ and $X\subseteq L_h$. Then $\zeta(T_h-X)\le 2^{m_1(X)}\,\zeta(T_h)$.*

Corollary 12 of [1] applies this with $X=\{\ell\}$ a single leaf, together with a matching lower bound, to conclude that $\gamma(T_h-\ell)=\gamma(T_h)$ and $\zeta(T_h-\ell)=2\,\zeta(T_h)$.

The statement places no restriction on $X$. In particular it covers sets $X$ that contain *both* children of some $p\in L_{h-1}$. Such a $p$ is counted by $m_1(X)$ only if exactly one of its children is deleted, so deleting both children contributes nothing to the right-hand side. Our results show that this case is where the bound breaks down.

**Our results.**

1. **Theorem 3.1.** For $h=2$ the bound fails on a tree with seven vertices: deleting both children of one vertex of $L_1$ gives $m_1(X)=0$ but $\zeta(T_2-X)=2>1=\zeta(T_2)$.
2. **Theorem 4.3.** For every $h\ge 9$ and every $1\le k\le 2^{h-9}$ there is a set $X\subseteq L_h$ with $m_1(X)=0$, $\gamma(T_h-X)=\gamma(T_h)$ and $\zeta(T_h-X)=3^k\,\zeta(T_h)$.
3. **Proposition 4.4.** For $h\in\{4,5,6,7,8\}$ the bound also fails, while for $h=3$ it holds for all $256$ subsets $X\subseteq L_3$.

Together these show that Theorem 11 of [1] holds for $h=3$ and fails for every other $h\ge 2$. In Section 5 we locate the gap in the published proof, and in Section 6 we give a proof of Corollary 12 that does not use Theorem 11. The other closed formulas of [1] that we tested (Theorems 3, 6, 8 and 10) agree with exact computation in every case we checked (Section 7).

## 2. A dynamic program and a scaling lemma

We count $\gamma$-sets of trees with the standard three-state dynamic program. It is convenient to phrase it over the semiring of pairs $(s,c)$, where $s\in\mathbb{Z}_{\ge 0}\cup\{\infty\}$ is a size and $c\in\mathbb{Z}_{\ge0}$ is a count, with operations

$$(s,c)\oplus(s',c') = \begin{cases}(s,c) & s<s',\\ (s',c') & s'<s,\\ (s,c+c') & s=s',\end{cases} \qquad (s,c)\otimes(s',c')=(s+s',\,cc').$$

Here $\oplus$ keeps the smaller size and adds the counts on ties, and $\otimes$ distributes over $\oplus$.

Let $R$ be a tree rooted at $r$. For a vertex $v$, let $R_v$ be the subtree of $v$ and $C(v)$ the set of children of $v$. A set $D\subseteq V(R_v)$ is *admissible* for $v$ if it dominates every vertex of $R_v$ except possibly $v$. We record a triple $\tau(v)=(\tau_0(v),\tau_1(v),\tau_2(v))$, where $\tau_j(v)$ is the pair (least size, number of sets of that size) over admissible sets $D$ of the following kind:

- $j=0$: $v\in D$;
- $j=1$: $v\notin D$ and some child of $v$ lies in $D$;
- $j=2$: $v\notin D$ and no child of $v$ lies in $D$.

(We use $(\infty,0)$ when no such set exists.) A vertex in $D$ dominates its parent, and a vertex outside $D$ with no neighbour in its own subtree in $D$ must be dominated by its parent. This gives

$$\tau_0(v)=(1,1)\otimes\bigotimes_{c\in C(v)}\bigl(\tau_0(c)\oplus\tau_1(c)\oplus\tau_2(c)\bigr),\qquad \tau_2(v)=\bigotimes_{c\in C(v)}\tau_1(c),$$

$$\tau_1(v)=\bigoplus_{\emptyset\ne S\subseteq C(v)} \left(\bigotimes_{c\in S}\tau_0(c)\otimes\bigotimes_{c\in C(v)\setminus S}\tau_1(c)\right),$$

with empty $\otimes$-products equal to $(0,1)$. For a leaf $v$ this gives $\tau(v)=((1,1),(\infty,0),(0,1))$. At the root, $\tau_0(r)\oplus\tau_1(r)=(\gamma(R),\zeta(R))$.

Each of the three right-hand sides is a $\oplus$-sum of $\otimes$-monomials, and every monomial contains exactly one factor coming from each child $c\in C(v)$. This yields the following lemma.

**Lemma 2.1 (scaling).** Let $R$ be a rooted tree, let $v$ be a vertex of $R$, and let $R'$ be obtained from $R$ by replacing the subtree $R_v$ with a rooted tree $Q$. Suppose that for some integer $\lambda\ge1$ and each $j\in\{0,1,2\}$, the pairs $\tau_j(\text{root of }Q)$ and $\tau_j(v)$ have the same size, and the count of the former is $\lambda$ times the count of the latter. Then $\gamma(R')=\gamma(R)$ and $\zeta(R')=\lambda\,\zeta(R)$.

*Proof.* We argue up the path from $v$ to the root. Let $u$ be the parent of $v$. In each formula for $\tau_j(u)$, every monomial has exactly one factor $\tau_i(v)$. Replacing all $\tau_i(v)$ by pairs with the same sizes and $\lambda$ times the counts leaves the size of every monomial unchanged and multiplies its count by $\lambda$. Hence the same monomials attain the minimum, and every $\tau_j(u)$ keeps its size while its count is multiplied by $\lambda$. Induction along the path reaches the root, where $\tau_0(r)\oplus\tau_1(r)$ keeps its size $\gamma$ and has its count multiplied by $\lambda$. $\square$

Applying Lemma 2.1 to several disjoint subtrees in turn multiplies the factors.

**Corollary 2.2.** If $R'$ is obtained from $R$ by replacing $k$ pairwise disjoint subtrees as in Lemma 2.1, each with the same factor $\lambda$, then $\gamma(R')=\gamma(R)$ and $\zeta(R')=\lambda^k\zeta(R)$.

## 3. The smallest counterexample

Label $T_2$ with root $0$, $L_1=\{1,2\}$, and $L_2=\{3,4,5,6\}$, where $3,4$ are the children of $1$ and $5,6$ are the children of $2$.

**Theorem 3.1.** Let $X=\{3,4\}$. Then $m_1(X)=0$ and $\zeta(T_2-X)=2>1=2^{m_1(X)}\zeta(T_2)$.

*Proof.* In $T_2$ each of $1,2$ has two leaf neighbours. A dominating set not containing $1$ must contain both $3$ and $4$, and a dominating set not containing $2$ must contain both $5$ and $6$. So every dominating set of size $2$ contains $1$ and $2$. Since $\{1,2\}$ dominates $T_2$ and a single vertex does not, $\gamma(T_2)=2$ and $\zeta(T_2)=1$.

The tree $T_2-X$ has edges $01$, $02$, $25$, $26$. No single vertex dominates it. A dominating set of size $2$ must contain $2$, by the argument above applied to the leaves $5,6$, and must dominate the leaf $1$, so it contains $0$ or $1$. Both $\{0,2\}$ and $\{1,2\}$ dominate $T_2-X$. Hence $\gamma(T_2-X)=2$ and $\zeta(T_2-X)=2$. Only the parent $1$ loses children, and it loses both, so $m_1(X)=0$. $\square$

## 4. The bound fails for every height except 3

Let $D_m$ be the tree $T_m$ with the two children of one vertex of $L_{m-1}$ deleted, rooted at the root of $T_m$. All vertices of $L_{m-1}$ are equivalent under automorphisms of $T_m$, so $D_m$ is well defined up to isomorphism. Write $\tau(T_m)$ and $\tau(D_m)$ for the triples at the roots.

**Lemma 4.1.** $\tau(T_9)=\bigl((293,1),(293,2),(292,1)\bigr)$ and $\tau(D_9)=\bigl((293,3),(293,6),(292,3)\bigr)$.

*Proof.* This is a finite computation with the recurrences of Section 2, using exact integer arithmetic (file `verify_theorem11.py`, Section 4 of its output). $\square$

So $\tau(D_9)$ has the same sizes as $\tau(T_9)$ and exactly three times the counts. The smallest $m$ with this property is $m=9$; for $m\le 8$ the triples differ in size or by a non-constant factor.

The consequences of Lemma 4.1 used below were also checked separately. A second, independently written program (file `independent_check.py`) computes the whole domination polynomial of $T_h$ and $T_h-X$. It reproduces the rows $2\le h\le 10$ of Table 1 and the example $h=10$, $k=2$ after Theorem 4.3.

**Lemma 4.2.** For every $m\ge 9$, $\tau(D_m)$ has the same sizes as $\tau(T_m)$ and exactly three times its counts.

*Proof.* $D_m$ is obtained from $T_m$ by replacing one subtree $T_9$, rooted at a vertex of $L_{m-9}$, with $D_9$. The argument of Lemma 2.1 shows that every triple along the path to the root, including the root, keeps its sizes and has its counts multiplied by $3$. $\square$

**Theorem 4.3.** Let $h\ge 9$ and $1\le k\le 2^{h-9}$. Choose distinct vertices $u_1,\dots,u_k\in L_{h-9}$. For each $i$ choose a vertex $p_i\in L_{h-1}$ in the subtree of $u_i$, and let $X$ be the set of children of $p_1,\dots,p_k$. Then

$$m_1(X)=0,\qquad \gamma(T_h-X)=\gamma(T_h),\qquad \zeta(T_h-X)=3^k\,\zeta(T_h).$$

In particular, $\zeta(T_h-X)>2^{m_1(X)}\zeta(T_h)$, so Theorem 11 of [1] fails for every $h\ge 9$. Taking $k=2^{h-9}$ gives a ratio $\zeta(T_h-X)\big/\bigl(2^{m_1(X)}\zeta(T_h)\bigr)=3^{2^{h-9}}$, which is unbounded.

*Proof.* Each $p_i$ loses both children, so $m_1(X)=0$. The subtrees of $u_1,\dots,u_k$ are pairwise disjoint copies of $T_9$, and $T_h-X$ is obtained from $T_h$ by replacing each of them with a copy of $D_9$. By Lemma 4.1 the hypotheses of Lemma 2.1 hold with $\lambda=3$, and Corollary 2.2 gives the result. $\square$

For example, with $h=10$ and $k=2$ one has $\gamma=585$ before and after the deletion, and $\zeta$ rises from $1$ to $9$. With $h=12$ and $k=8$, $\zeta$ rises from $3$ to $19683=3\cdot 3^8$. These values were checked by direct computation on the trees themselves (Section 5 of the output of `verify_theorem11.py`).

The remaining heights are covered by a single sibling pair. Table 1 lists, for $2\le h\le 16$, the values for $X$ equal to the two children of one vertex of $L_{h-1}$. In this case $m_1(X)=0$, so Theorem 11 of [1] asserts $\zeta(T_h-X)\le\zeta(T_h)$.

**Table 1.** Deleting the two children of one vertex of $L_{h-1}$.

| $h$ | $\gamma(T_h)$ | $\zeta(T_h)$ | $\gamma(T_h-X)$ | $\zeta(T_h-X)$ | bound of [1] |
|---:|---:|---:|---:|---:|:---|
| 2 | 2 | 1 | 2 | 2 | violated |
| 3 | 5 | 3 | 4 | 1 | holds |
| 4 | 9 | 1 | 9 | 3 | violated |
| 5 | 18 | 1 | 18 | 3 | violated |
| 6 | 37 | 3 | 37 | 11 | violated |
| 7 | 73 | 1 | 73 | 3 | violated |
| 8 | 146 | 1 | 146 | 3 | violated |
| 9 | 293 | 3 | 293 | 9 | violated |
| 10 | 585 | 1 | 585 | 3 | violated |
| 11 | 1170 | 1 | 1170 | 3 | violated |
| 12 | 2341 | 3 | 2341 | 9 | violated |
| 13 | 4681 | 1 | 4681 | 3 | violated |
| 14 | 9362 | 1 | 9362 | 3 | violated |
| 15 | 18725 | 3 | 18725 | 9 | violated |
| 16 | 37449 | 1 | 37449 | 3 | violated |

**Proposition 4.4.** Theorem 11 of [1] fails for $h\in\{2,4,5,6,7,8\}$ and holds for $h=3$. For $h\le 4$ the full picture is as follows: among all subsets $X\subseteq L_h$, the bound is violated by $6$ of the $16$ subsets for $h=2$, by none of the $256$ subsets for $h=3$, and by $58975$ of the $65536$ subsets for $h=4$.

*Proof.* The failures for $h\in\{2,4,\dots,8\}$ are the rows of Table 1, computed exactly with the recurrences of Section 2. For $h=2$ this is Theorem 3.1. For $h=4$ the values were also confirmed by brute-force enumeration of all dominating sets of size $9$ (file `independent_check.py`), which finds exactly one $\gamma$-set of $T_4$ and exactly three $\gamma$-sets of $T_4-X$. The statement for $h=3$ and the counts for $h\le 4$ come from an exhaustive computation over all subsets $X\subseteq L_h$ (Section 2 of the output of `verify_theorem11.py`). $\square$

The largest violation for $h=4$ is a ratio of $40$. It is attained by deleting four sibling pairs, one below each vertex of $L_2$; this has $m_1(X)=0$ and $\zeta(T_4-X)=40$, while $\zeta(T_4)=1$.

## 5. Where the published argument breaks

The proof of Theorem 11 in [1] starts from a $\gamma$-set $D$ of $T_h-X$ and forms a set $\pi(D)\subseteq V(T_h)$ by replacing every leaf of $T_h-X$ that lies in $L_h$ and belongs to $D$ with its parent. It then states that this replacement "preserves domination, and hence $\pi(D)$ dominates $T_h$". From this it concludes that $\pi(D)$ is a $\gamma$-set of $T_h$, and it bounds the number of preimages of each $\gamma$-set of $T_h$ by $2^{m_1(X)}$. In that count, a parent whose two children are both deleted is treated as forced in the same way as in $T_h$.

The claim that $\pi(D)$ dominates $T_h$ fails as soon as a vertex $p\in L_{h-1}$ loses both of its children. In $T_h-X$ such a $p$ is a leaf, and a $\gamma$-set of $T_h-X$ may dominate $p$ from its parent instead of containing $p$. Then nothing in $\pi(D)$ dominates the deleted children of $p$ in $T_h$. In the example of Theorem 3.1, $D=\{0,2\}$ is a $\gamma$-set of $T_2-X$ that contains no leaves, so $\pi(D)=\{0,2\}$, and this set does not dominate the vertices $3$ and $4$ of $T_2$. Such failures are common. Over all $X\subsetneq L_h$ and all $\gamma$-sets $D$ of $T_h-X$, $\pi(D)$ fails to dominate $T_h$ in $10$ of the $41$ pairs $(X,D)$ for $h=2$, and in $802$ of the $2477$ pairs for $h=3$ (file `independent_check.py`). The extra freedom gained this way propagates up the tree and produces the factor $3$ in Lemma 4.1.

When $X$ contains at most one child of each parent, in particular when $X=\{\ell\}$ is a single leaf, no parent becomes a leaf and this obstruction does not arise. In the single-leaf case the conclusion is correct (Section 6).

## 6. A proof of Corollary 12

Corollary 12 of [1] states that $\gamma(T_h-\ell)=\gamma(T_h)$ and $\zeta(T_h-\ell)=2\,\zeta(T_h)$ for every $h\ge2$ and every leaf $\ell$. For the lower bound $\zeta(T_h-\ell)\ge2\,\zeta(T_h)$, the published proof swaps the parent of $\ell$ for the sibling of $\ell$. This correctly produces two distinct dominating sets of $T_h-\ell$ of size $\gamma(T_h)$ from each $\gamma$-set of $T_h$. To conclude that these sets are minimum one also needs $\gamma(T_h-\ell)\ge\gamma(T_h)$. The argument given for this (adding $\ell$ to a dominating set of $T_h-\ell$) only yields $\gamma(T_h)\le\gamma(T_h-\ell)+1$, although the inequality itself is true. The upper bound is taken from Theorem 11. The statement itself is true, and the scaling lemma proves both bounds, and the equality of domination numbers, directly.

Let $E_m$ be $T_m$ with one leaf deleted, rooted at the root of $T_m$.

**Lemma 6.1.** $\tau(T_3)=\bigl((5,1),(5,2),(4,1)\bigr)$ and $\tau(E_3)=\bigl((5,2),(5,4),(4,2)\bigr)$.

*Proof.* This is a direct computation with the recurrences of Section 2 (Section 4 of the output of `verify_theorem11.py`). $\square$

**Proposition 6.2.** For every $h\ge 2$ and $\ell\in L_h$, $\gamma(T_h-\ell)=\gamma(T_h)$ and $\zeta(T_h-\ell)=2\,\zeta(T_h)$.

*Proof.* For $h\ge3$, $T_h-\ell$ is obtained from $T_h$ by replacing the copy of $T_3$ rooted at the ancestor of $\ell$ in $L_{h-3}$ with $E_3$. By Lemma 6.1, Lemma 2.1 applies with $\lambda=2$. For $h=2$, take $\ell=3$ in the labelling of Section 3; the other leaves are symmetric to it. The tree $T_2-\ell$ has edges $01$, $02$, $14$, $25$, $26$, and no single vertex dominates it. Vertex $2$ has two leaf neighbours, so it lies in every dominating set of size $2$. The second vertex must dominate $1$ and $4$, so it is $1$ or $4$. Both $\{1,2\}$ and $\{2,4\}$ dominate $T_2-\ell$. Hence $\gamma(T_2-\ell)=2=\gamma(T_2)$ and $\zeta(T_2-\ell)=2=2\,\zeta(T_2)$. $\square$

## 7. Concluding remarks

**Other results of [1].** We checked the remaining closed formulas of [1] that concern $\gamma$ and $\zeta$ against exact computation. Theorem 3 (uniform pendant paths, $1\le n\le30$, $1\le r\le4$), Theorem 6 (interior pendants, $2\le n\le 30$), Theorem 8 (alternating combs, $2\le n\le 30$, with $F_1=F_2=1$) and Theorem 10 (complete binary trees, $1\le h\le16$) agree in all $223$ instances tested. The counterexamples above concern Theorem 11 alone.

**A corrected bound.** A natural repair would be to charge a factor for each parent that loses both children. Writing $m_2(X)$ for the number of such parents, a bound of the form $\zeta(T_h-X)\le 2^{m_1(X)}3^{m_2(X)}\zeta(T_h)$ is suggested by Theorem 4.3. It is also false: for $h=6$ and a single sibling pair, $\zeta(T_6-X)=11>9=3\,\zeta(T_6)$ (Table 1). The transient behaviour at $h=6$ reflects the fact that $\tau(D_m)$ settles into the exact multiple $3\,\tau(T_m)$ only from $m=9$ on. This leaves an open problem.

**Problem 7.1.** Determine $\max_{X\subseteq L_h}\zeta(T_h-X)/\zeta(T_h)$ as a function of $h$.

Over all proper subsets $X\subsetneq L_h$, the maximum equals $4$ for $h=2$, $40/3$ for $h=3$ and $640$ for $h=4$ (Section 2 of the output of `verify_theorem11.py`). For $h=3$ the maximum is attained by deleting one child of each vertex of $L_2$, so $m_1(X)=4$ and the bound of [1] still holds there. Theorem 4.3 shows that it is at least $3^{2^{h-9}}$ for $h\ge 9$.

## Data availability

All computations are reproducible with two Python scripts that use only the standard library. They are available, with their complete output, at <https://github.com/Burlierbeaver/binary-tree-dominion-counterexample>. The script `verify_theorem11.py` implements the recurrences of Section 2 with exact integer arithmetic and produces every number in this note. The script `independent_check.py` was written separately and does not share code with it. It recomputes the key values by brute-force enumeration of dominating sets (for $T_2$ and $T_4$) and by computing the full domination polynomial of each tree. All values agree.

## Declaration of generative AI and AI-assisted technologies in the writing process

During the preparation of this work the author used Claude (Anthropic) to carry out the computations reported in Sections 4, 6 and 7, to write the two verification scripts described under Data availability, and to prepare a first draft of the manuscript. The author reviewed and edited the content as needed and takes full responsibility for the content of the publication.

## References

[1] J. Allagan, E. Gray, J. Sawyer and G. Morgan, Four dominion growth regimes in trees: forcing, Fibonacci enumeration, periodicity, and stability, arXiv:2601.03485v1 [math.CO], 2026.

[2] T. W. Haynes, S. T. Hedetniemi and P. J. Slater, *Fundamentals of Domination in Graphs*, Marcel Dekker, New York, 1998.
