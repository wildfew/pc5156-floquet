# Explicit pulse construction log

## 2026-12-06

- Replaced the resonant two-state rotation with $e^{-i\delta X_1\cdots X_N}$. The polarized pair incurs the same cat splitting. Each remaining complementary pair has a two-by-two spectrum with eigenangles $\pm\arccos(\cos\delta\cos\theta_S)$.
- Used binary subset-sum separation to bound every proper $|\sin\theta_S|$ away from zero by $g_N=2\varepsilon/(N+1)$. The proof handles even $N$ through the odd binary numerator on the middle cardinality layer.
- Derived a closed-form square-root-angle specialization of the five-factor anticommuting Pauli synthesis. Opened the full Clinton–Bausch–Cubitt paper and credited its matching factor sequence in the note. [Lemma 8, Eq. (46)](https://arxiv.org/pdf/2003.06886#page=25)
- Recursed by bisecting the number of bonds and overlapping at one site. This yields at most $5^{\lceil\log_2(N-1)\rceil}$ pulse factors and leads to a specified $\delta_N$ of at least $\exp[-O_x(N\log N)]$ at fixed $x>\pi$. Reserved sufficient time for exact-area smoothing under the same per-site strength cap.
- Controlled expectations in proper strings by the difference between the exact signed angle and the unperturbed angle, plus the spectral admixture times the spectral diameter of the candidate logarithm. Any log with $\mathcal L_0\le\pi$ has spectral diameter at most $2\pi N$. Thus no cap on individual integer lifts is needed.
- Applied the single-spin path bound to the approximate proper-string expectations and the unchanged full-support witness to the polarized pair. This gives the stated lower bound for every branch and decomposition.
- Bounded the minimum spectral gap of the explicit propagator and transported arbitrary low-cost branches through small operator-norm changes using one-dimensional spectral projections. The resulting finite-volume stability radius has a quantitative bound at the selected splitting.
- Checked the Markdown display delimiters and local links. The accompanying finite-precision replay checks signed Pauli pulse words and their time budget separately from the analytical estimates. [Verification](../verification.md)

### Integration with the inclusive threshold

- Added the pulse-count and splitting theorem to the main manuscript. Clarified that the stability argument caps the unweighted dimensionless norm $\mathcal L_0(A)$ and derives all weighted bounds from it. The explicit drives supply the obstruction above $NJT=\pi$, while the separate upper-bound proof covers equality. [Main manuscript](../paper.md) · [Exact upper bound](../upper-bound.md)
