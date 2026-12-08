# A counterexample to a leaf-deletion bound for minimum dominating sets of complete binary trees

Paper and verification code for a short note by **Jack Laclair** (December 2026) on Theorem 11 of

> J. Allagan, E. Gray, J. Sawyer and G. Morgan, *Four dominion growth regimes in trees: forcing, Fibonacci enumeration, periodicity, and stability*, [arXiv:2601.03485v1](https://arxiv.org/abs/2601.03485) (2026).

Theorem 11 of that preprint states that for every height h ≥ 2 and every set X of leaves of the complete binary tree T_h,

    ζ(T_h − X) ≤ 2^{m_1(X)} · ζ(T_h),

where ζ counts minimum dominating sets and m_1(X) is the number of parents that lose exactly one child.

## Results

| Result | Statement |
|---|---|
| Theorem 3.1 | Smallest counterexample: T_2 (7 vertices) with both children of one vertex deleted has m_1 = 0 but ζ = 2 > 1 = ζ(T_2). |
| Theorem 4.3 | For every h ≥ 9 and 1 ≤ k ≤ 2^(h−9), deleting k well-separated sibling pairs gives m_1 = 0, the same domination number, and ζ(T_h − X) = 3^k · ζ(T_h). The violation factor is unbounded. |
| Proposition 4.4 | The bound also fails for h = 4,…,8, and holds for h = 3 (all 256 leaf subsets). So Theorem 11 is true only for h = 3. |
| Section 5 | The published proof asserts that a mapped set π(D) dominates T_h; this fails whenever a parent loses both children. |
| Proposition 6.2 | Corollary 12 of the preprint (single-leaf deletion doubles ζ) is true; a proof independent of Theorem 11 is given. |

The preprint's other closed formulas (Theorems 3, 6, 8 and 10) were checked and agree with exact computation in all 223 instances tested.

## Files

- `paper/paper.pdf`, the note (7 pages); `paper/paper.md` (source); `paper/paper.docx` (Word)
- `code/verify_theorem11.py`, exact dynamic program (Section 2 of the note); produces every number in the note
- `code/independent_check.py`, separately written check: brute-force enumeration of dominating sets and full domination polynomials
- `results/`, complete output of both scripts

## Reproduce

Python 3.8+, standard library only.

```bash
cd code
python3 verify_theorem11.py  > ../results/verify_theorem11.txt   # about 10 s
python3 independent_check.py > ../results/independent_check.txt  # about 1-2 min
```

## License

Code: MIT (see `LICENSE`). The paper text is © the author.
