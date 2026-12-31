# Reflected p-Sine Domination and Sharp Conditional Eigenvalue Ratio Curves for the Repulsive Dirichlet-Robin 1D p-Laplacian with Nonnegative Potentials

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822569.svg)](https://doi.org/10.5281/zenodo.25822569)

Archived at [doi:10.5281/zenodo.25822569](https://doi.org/10.5281/zenodo.25822569).

Consider the one-dimensional $p$-Laplacian eigenvalue problem on $[0, 1]$ ($p \in (1, \infty)$) with Dirichlet condition $u(0) = 0$, repulsive Robin boundary condition $|u'(1)|^{p-2} u'(1) + \alpha |u(1)|^{p-2} u(1) = 0$ ($\alpha > 0$), and nonnegative potential $V \in L^1_+([0, 1])$. This work determines the sharp conditional supremum of $\lambda_j(V; \alpha, p)$ for every integer $j \ge 2$ at fixed ground eigenvalue $\lambda_1(V; \alpha, p) = L$.

## Main results

- **Reflected $p$-sine domination (Theorem 1).** For every $p \in (1, \infty)$, every integer $j \ge 2$, every real $r \ge j$, and every $x \in [0, j \pi_p / r]$, the generalized sine satisfies $|\sin_p(rx)| \le r \sin_p(x)$, with strict inequality on $(0, j \pi_p / r)$ whenever $r > 1$. This extends first-quadrant chord bounds across the repulsive second quadrant $(\pi_p/2, \pi_p)$.
- **Exact fixed-ground conditional curve (Theorem 2).** Given $\lambda_1(V) = L = (p-1) k^p > \lambda_1(0; \alpha, p)$, every $V \in L^1_+([0, 1])$ satisfies $\lambda_j(V) < L \cdot r_*(k; \alpha, p, j)^p$, where $r_* \in (j, 2j - 1)$ is the unique positive root of $r F(k) = (j - 1)\pi_p + F(rk)$ with $F(k) = \pi_p - \arctan_p(k / \alpha^{1/(p-1)})$. The bound is strictly unattained in $L^1_+$ and sharply approached by left step barriers $H \mathbf{1}_{[0, b_H]}$ as $H \to \infty$ with $b_H \to 1 - F(k)/k$ (while at the free threshold $L = \lambda_1(0; \alpha, p)$, equality is attained uniquely at $V \equiv 0$).
- **Monotonicity and Dirichlet jump (Theorem 3 and Corollary 1).** Theorem 3 proves that $r_*(k; \alpha, p, j)$ increases strictly with $k$ (and decreases strictly with $\alpha$), approaching $2j - 1$ as $k \to \infty$ with leading rate $O(k^{1-p})$ and remainder $O(k^{2-2p})$. Corollary 1 proves that the unrestricted ratio supremum $\sup_{V \in L^1_+} \lambda_j(V)/\lambda_1(V)$ equals $(2j - 1)^p$ for every finite $\alpha \ge 0$ and jumps discontinuously to $j^p$ in the Dirichlet limit $\alpha = \infty$.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `repulsive-plaplacian-dirichlet-robin-conditional-curve.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`lean/Challenge.lean` statement boundary + zero-sorry proofs in `lean/RepulsivePLaplacian/Basic.lean`) |
| `code/` | 50-digit pure-Python mpmath and IEEE-754 RK4 verification, figure script, and zero-libm C99 certifier |
| `figures/` | the three figures (`fig1` to `fig3`) |
| `results/` | archived outputs from Python, C99 (`-O0 == -O2 == UBSan`), and Lean builds |
| `PROVENANCE.md` | authorship, cross-family refereeing, and unformalized lemma inventory |

## Verification

```
pip install -r code/requirements.txt
make check      # 50-digit mpmath and IEEE-754 RK4 shooting verification
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan, FMA=0, --selftest)
make figures    # redraws the three figures
make pdf        # compiles the paper and intro PDFs via mdtexpdf
make lean       # builds the Lean 4 formalization on Mathlib v4.36.0
```

## Cite as

Michaël Perreault, *Reflected p-Sine Domination and Sharp Conditional Eigenvalue Ratio Curves for the Repulsive Dirichlet-Robin 1D p-Laplacian with Nonnegative Potentials*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
