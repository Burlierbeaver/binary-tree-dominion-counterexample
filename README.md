# A Counterexample to a Leaf-Deletion Bound for Minimum Dominating Sets of Complete Binary Trees

**Jack Laclair**, University of Oklahoma. December 2026.

This repository contains a short mathematical note and the code that verifies every computational claim in it. The note concerns Theorem 11 of

> J. Allagan, E. Gray, J. Sawyer and G. Morgan, *Four dominion growth regimes in trees: forcing, Fibonacci enumeration, periodicity, and stability*, arXiv:[2601.03485v1](https://arxiv.org/abs/2601.03485) [math.CO], 2026.

## Abstract

For a graph $G$, let $\gamma(G)$ be its domination number and let $\zeta(G)$, the *dominion* of $G$, be the number of minimum dominating sets of $G$. Let $T_h$ be the complete binary tree of height $h$, and for a set $X$ of leaves of $T_h$ let $m_1(X)$ be the number of parents of leaves that lose exactly one child when $X$ is deleted. Theorem 11 of the preprint above states that $\zeta(T_h - X) \le 2^{m_1(X)}\,\zeta(T_h)$ for every $h \ge 2$ and every set $X$ of leaves. We show that this bound is false for every $h \ge 2$ except $h = 3$. The smallest counterexample has seven vertices. Moreover, the bound fails by an unbounded factor: for every $h \ge 9$ there are sets $X$ with $m_1(X) = 0$ and $\zeta(T_h - X) = 3^{2^{h-9}}\,\zeta(T_h)$. The proofs combine an elementary scaling lemma for the standard tree dynamic program with a single finite computation. We also identify the step where the published argument breaks, and we give a proof of the corollary on single-leaf deletion that does not depend on the false bound.

## Main results

| Result in the note | Statement |
|---|---|
| Theorem 3.1 | For $h = 2$, deleting both children of one vertex of $L_1$ gives $m_1(X) = 0$ but $\zeta(T_2 - X) = 2 > 1 = \zeta(T_2)$. |
| Theorem 4.3 | For $h \ge 9$ and $1 \le k \le 2^{h-9}$, deleting $k$ sibling pairs in distinct subtrees of height 9 gives $m_1(X) = 0$, $\gamma(T_h - X) = \gamma(T_h)$ and $\zeta(T_h - X) = 3^k\,\zeta(T_h)$. |
| Proposition 4.4 | The bound also fails for $h \in \lbrace 4, \dots, 8 \rbrace$ and holds for $h = 3$ (all 256 subsets of leaves). |
| Section 5 | The published proof asserts that a mapped set $\pi(D)$ dominates $T_h$. This fails whenever a parent loses both of its children. |
| Proposition 6.2 | Corollary 12 of the preprint, $\zeta(T_h - \ell) = 2\,\zeta(T_h)$ for a single leaf $\ell$, is true; a proof independent of Theorem 11 is given. |

The remaining closed formulas of the preprint that were tested (Theorems 3, 6, 8 and 10) agree with exact computation in all 223 instances checked.

## Repository contents

```
paper/
  paper.pdf                 The note (7 pages)
  paper.tex                 LaTeX (amsart) source of the note
  paper.md                  Markdown source used to produce paper.pdf and paper.docx
  paper.docx                Word version
code/
  verify_theorem11.py       Primary verification: exact tree dynamic program (Section 2 of the note)
  independent_check.py      Independent verification: brute force and domination polynomials
results/
  verify_theorem11.txt      Complete output of verify_theorem11.py
  independent_check.txt     Complete output of independent_check.py
reproduce.sh                Re-runs both scripts and compares with the archived logs
CITATION.cff                Citation metadata
LICENSE                     MIT License (code)
```

## Verification methodology

All counts are exact; the programs use Python's arbitrary-precision integers and no floating-point arithmetic in any count.

1. **Primary computation** (`code/verify_theorem11.py`). Implements the three-state dynamic program of Section 2 of the note, which returns $\gamma(T)$ and $\zeta(T)$ for any tree. It produces every number in the note, including the exhaustive search over all $2^{2^h}$ leaf subsets for $h \le 4$ and the base cases of the two scaling lemmas (Lemmas 4.1 and 6.1). Output sections 0–6 are cited by number in the note.
2. **Independent computation** (`code/independent_check.py`). Written separately and sharing no code with the primary script. It recomputes the key values by brute-force enumeration of dominating sets (for $T_2$ and $T_4$) and by computing the full domination polynomial of each tree. It also tests, case by case, the step of the published proof identified in Section 5.

The two methods agree on every value they both compute.

## Reproducing the results

Requirements: Python 3.8 or later. No third-party packages are needed.

```bash
git clone https://github.com/Burlierbeaver/binary-tree-dominion-counterexample
cd binary-tree-dominion-counterexample
./reproduce.sh
```

`reproduce.sh` runs both scripts (about two minutes in total) and checks that their output is identical to the archived logs in `results/`. The scripts can also be run individually:

```bash
cd code
python3 verify_theorem11.py      # about 10 seconds
python3 independent_check.py     # about 1-2 minutes
```

## Citation

If you refer to this work, please cite:

```bibtex
@misc{laclair2026leafdeletion,
  author       = {Laclair, Jack},
  title        = {A Counterexample to a Leaf-Deletion Bound for Minimum Dominating Sets of Complete Binary Trees},
  year         = {2026},
  howpublished = {\url{https://github.com/Burlierbeaver/binary-tree-dominion-counterexample}},
  note         = {Comment on Theorem 11 of arXiv:2601.03485}
}
```

## Declaration of generative AI use

During the preparation of this work the author used Claude (Anthropic) to carry out the computations, to write the two verification scripts and to prepare a first draft of the manuscript. The author reviewed and edited the content as needed and takes full responsibility for the content of the publication.

## License

The code in this repository is released under the MIT License (see `LICENSE`). The text of the note is © 2026 Jack Laclair, all rights reserved.
