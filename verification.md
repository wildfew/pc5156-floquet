# Verification

The submitted negative proof for PC-005156 compiles on Lean 4.35.0 with Mathlib v4.35.0. The registered official comparator still targets the affirmative statement. The notes below document the earlier numerical and access checks. [Current compiler output](check_output.txt) · [Reproduction](README.md#reproduce-the-checks)

## Reproduce the exact arithmetic checks

From the repository root with Python 3.10 or later, run

```sh
python scripts/verify_obstruction.py
```

The script uses the Python standard library. Its exact rational quantities are angles in units of $\pi$, and it rounds only displayed decimals. The saved run covers $2\le N\le12$ at $NJT/\pi=1.000001$ and $1.2$. It separately enumerates the Pauli Lie closure of nearest-neighbor controls for $2\le N\le7$. [Script](scripts/verify_obstruction.py) · [Saved output](results/obstruction-check.txt)

### Spectral and branch checks

- For each $N$ the weights are proportional to $1+\varepsilon 2^{i-1}$, with $\varepsilon=2^{-N}\min\{1,NJT/\pi-1\}$ and $i=1,\ldots,N$, as in Eq. (3) of the manuscript. The script verifies normalization and strict time slack. Enumeration finds precisely one coincident residue modulo $2\pi$, from the two polarized states. The two split cat residues are distinct from each other and from every other residue. The chosen illustrative splitting is $\min_i b_i/100$. Its control time is unspecified. The manuscript uses an angle inside the neighborhood obtained by the small-time control argument. [Analytical proof](paper.md)
- At zero splitting, the initial one-site diagonal generator $A=\sum_i b_i Z_i$ is itself an exact logarithm with unweighted per-site norm at most $b_{\max}$. This checks the role of simplicity in the perturbation argument. At degeneracy the logarithm can choose its own eigenbasis in the two-dimensional resonant subspace.
- For equal cat integers the two polarized diagonal entries equal the common cat midpoint. Write each diagonal entry as the unfolded energy plus $2\pi$ times an integer, using $+\pi$ and $-\pi$ for the two polarized unfolded energies. Their integer corrections differ by one. A monotone one-spin path has a nonzero integer increment $q$ on at least one step. On the step that flips site $i$, $|q-b_i/\pi|\ge 1-b_i/\pi$ for every nonzero integer $q$, with equality at $q=1$. Thus the sum of the nearest-integer and path arguments covers arbitrary lifts. The script also checks an attaining lift on every hypercube edge. Its branch correction is the bit at a site of largest weight. It exhibits $2(\pi-b_{\max})$ as the exact minimax of the largest one-spin diagonal jump in this case.
- For unequal cat integers, the magnitude of the polarized off-diagonal element divided by $\pi$ is $|\delta/\pi+q|$ for an arbitrary nonzero integer $q$. For $0<\delta/\pi<1/2$ its minimum is $1-\delta/\pi$, attained at $q=-1$. The script checks the cat basis formula with concrete lifts, including integers of magnitude $10^{100}$, and checks the attaining value. The unrestricted integer inequality follows directly from $|q|\ge1$.
- The two witnesses lower-bound any interaction decomposition. A diagonal difference for a one-spin flip can receive contributions only from terms containing the changed site, with each difference bounded by twice its term norm. A polarized off-diagonal element receives contributions only from full-support terms, since the states differ on every site. If $A=TK$, the common bound in the script is $L_0(A)\ge\pi-b_{\max}$, with its hypotheses $\delta <b_{\max}$ and $\sum_i b_i=\pi$ checked for the illustrated spectra. [Analytical proof](paper.md)
- The script checks the squared operator-norm distance in Eq. (8). With a nonzero polarized midpoint, the endpoint block of $A-A_0$ has norm at least $2\pi$. A zero midpoint requires an odd relative lift, with the smallest off-diagonal cost attained at $n_+=-1$ and $n_-=0$. Keeping the original lifts on every other state attains the resulting distance $\sqrt{\pi^2+(\pi-\delta)^2}$. [Analytical proof](paper.md)

### Pauli Lie closure

The script represents Pauli strings by binary $X$ and $Z$ masks. Noncommuting strings have odd symplectic parity and their bracket generates the XOR string up to a nonzero scalar. Iterating brackets with the original generators suffices by Jacobi. One-site Pauli controls and nearest-neighbor $ZZ$, a subset of the manuscript’s controls, generate all $4^N-1$ traceless strings on the tested chains. The result checks the finite-size algebra. The analytic rank argument and finite-word reachability proof establish exact implementability for arbitrary $N$. [Analytical proof](paper.md)

## Reproduce the constructive pulse words

This second script implements the global Pauli variant $U'=e^{-i\delta X^{\otimes N}}D$ from the constructive note. It uses Python 3.10 or later and only the standard library. It evaluates trigonometric functions in Decimal arithmetic with convergent power series in the ranges used by the script. For the default suite and to print the signed angles of one chain’s pulses in chronological order, run

```sh
python scripts/verify_pulses.py
python scripts/verify_pulses.py --sites 3 --show-word
```

The initial stage consists of simultaneous one-site $Z$ rotations with angles $b_i$ from Eq. (3) of the manuscript. They fit in time $b_{\max}/J$ at constant amplitude. The script decomposes the subsequent rotation in $X^{\otimes N}$ into Pauli rotations on nearest-neighbor bonds using the five-factor spin identity and balanced overlapping supports. It uses the splitting $\delta_N$ from Eq. (1) of the constructive note, including the limit set by the bound on the logarithm branch error. The script checks that the Pauli pulses occupy at most one quarter of the time $T-b_{\max}/J$ at constant amplitude. This leaves time for the smoothing in the constructive proof. The output reports constant-amplitude durations in units with $J=1$. [Constructive proof](constructive.md) · [Script](scripts/verify_pulses.py)

The script replays the entire word following $D$ by applying the signed Pauli action to the full matrix. Its target is built directly from the two nonzero entries in each column of $e^{-i\delta X^{\otimes N}}D$. It checks support and duration, the lower bound on the interior-string phase sines, the bound on the logarithm branch error from Eq. (4), the polarized flip magnitude $|\sin\delta|$, and the Frobenius residual to the target. The last column divides that residual by $2\sin(\delta/2)$, the operator-norm distance of the target from $D$. The nonzero flip and the relative residual independently resolve the difference from omitting the pulse word. The results are finite-precision replay checks. The pulse identity and the timing bound are analytic. [Saved output](results/pulse-check.txt)

The default run at 110 decimal digits passed for $N=3,4,5$ at $NJT/\pi=1.000001$ and $1.2$. At $N=5$ and $NJT/\pi=1.000001$, 25 pulses took $6.37847\times10^{-9}$ of the $4.35896\times10^{-7}$ available time, with target angle $9.51261\times10^{-38}$ and relative residual $2.52\times10^{-72}$. An additional run with `--sites 2 3 4 5 6 --precision 130` resolved the $N=6$ angle $1.34688\times10^{-81}$ at the smaller margin. [Saved default output](results/pulse-check.txt)

## Reproduce the homogeneous-drive checks

From the repository root with NumPy installed, run

```sh
python scripts/verify_homogeneous.py
```

The saved run tests $N=4,5,6$ at a moderate angle $\delta=0.07$. It checks the two simple polarized cat eigenvectors, exact logarithm branches that mix degenerate complementary blocks, the telescoping commutator identity and the one-spin matrix elements. A separate test compares a declared-support double-commutator bound and the unit-time conjugation remainder with direct matrix calculations. The largest logarithm exponentiation residual in the moderate-angle tests was $2.47\times10^{-14}$. [Script](scripts/verify_homogeneous.py) · [Saved output](results/homogeneous-check.txt)

The same script replays the specified small-angle pulse words for $N=4,5,6$ at $x=3.35$ using 110-digit Decimal arithmetic. For $N=6$, 41 pulses resolve a target angle of $1.522\times10^{-52}$ with a maximum componentwise replay error divided by the angle of $2.63\times10^{-58}$. The analytical supplement gives the $J\sqrt N/(x\sqrt{M_\kappa})$ lower bound at fixed $\kappa>0$ and the control's derivative estimates for arbitrary $N\ge4$. [Supplement C](homogeneous.md) · [Saved output](results/homogeneous-check.txt)

## Upper-bound diagnostics

The sufficient bound for $NJT\le\pi$ is analytic. Exploratory NumPy and SciPy checks covered connected-coefficient cancellation and a factorized model with two interacting sites at the endpoint. They also tested a purely on-site drive at $NJT=\pi$ with a Floquet eigenvalue of $-1$. [Upper-bound proof](upper-bound.md) · [Numerical models and observed residuals](notes/upper-log.md)

## Official Physics Commons checker

### Public problem and proof scope

The public catalogue records `status: open`, `verification: lean`, and a scoped checker whose stated target is the affirmative uniform existence bound at a sublinear frequency. The public question expressly allows a negative result showing an obstruction to that bound. The catalogue entry describes a target for formal verification. It supplies no proof, checker pass, or acceptance decision for that target. A proof of a formal milestone and review of how its statement matches the underlying problem are distinct steps in the official workflow. [Public problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156) · [Catalogue data](https://openrsi.foundation/openrsi-physics/data/commons_founding.json) · [Official workflow](https://github.com/OpenRSI-Foundation/physics-commons/blob/main/join.txt)

| Aspect | Public question and manuscript result | Detail requiring the Lean statement |
| --- | --- | --- |
| Quantifiers and input | For fixed body bound $k$ and fixed finite on-site dimension, the question asks for a single $f(N)=o(N)$ and constants $C,\kappa>0$ uniform in the class. For every eligible $N,T,H$ with the same per-site bound $J$ and $1/T\ge Jf(N)$, there must exist a Hermitian $K$ and a weighted decomposition. The manuscript handles arbitrary $J>0$, $T>0$, and $f$. At fixed $k\ge2$, the guarantee for all sufficiently large $N$ is equivalent to $f(N)\ge N/\pi$ eventually. Necessity already holds for dimension two and nearest-neighbor terms. At $k=1$, independent on-site evolution gives a bound at any frequency. | The formal domain, permitted $N$, body bounds, normalization of $J$, and quantifier order. |
| Drive regularity | The public text specifies periodicity and a per-site operator-norm bound. The upper proof works with integrable Hermitian terms. The main obstruction uses smooth bounded drives chosen for each size and period. Its trigonometric-polynomial version allows the number of harmonics to depend on the instance. Supplement C uses identical static on-site fields and provides uniform, vanishing bounds on every fixed-order scaled derivative of the control. It retains an exact common resonance and size-dependent pulses with infinite Fourier support. | Any extra restriction on allowed waveform, fixed harmonic degree, bandwidth, derivatives, or families as $N$ varies. |
| Logarithm and phase | The public equality $e^{-iTK}=U(T)$ specifies a full-space exact logarithm. The lower bound tests all Hermitian branches. Multiplying the propagator by a scalar phase preserves the manuscript's obstruction, since a phase shift changes only the scalar part of a candidate logarithm and the witnesses are insensitive to it. | Whether exactness is checked on the full space, projectively or on a restricted sector, and whether the formal log comes with a designated branch or spectral condition. |
| Scalar support | The incidence sum runs over $X\ni i$ and so omits $X=\varnothing$. The manuscript allows an empty-support scalar term at zero cost on both sides, and gives the same upper estimate with both empty supports omitted. The witnesses apply under either matched convention. | Whether the formal decomposition permits empty-support terms, restricts their phases, or imposes further trace conditions. |
| Interaction norm | The public weight is $e^{\kappa|X|}$ on support cardinality. The upper result controls this weight. The main obstruction already bounds the unweighted infimum over all decompositions. Supplement C proves a growing lower bound of order $J\sqrt N$ at fixed $x$ and $\kappa>0$. | The formal support representation, any geometric weight or range requirement, and how the decomposition is quantified. |

To see the quantifier obstruction directly, fix $J>0$ and any $x>\pi$. For a proposed $f(N)=o(N)$, the periods $T=x/(NJ)$ meet $1/T\ge Jf(N)$ for all sufficiently large $N$. The constructed drive at each such $N$ has $\mathcal L_0(K)/J>\pi N/x-1$ for every exact logarithm. This diverges despite the fixed on-site dimension and body bound. The same contradiction applies to an affirmative formal claim if it uses these quantifiers, this exactness and norm requirement, and admits the constructed drives for arbitrarily large $N$. The public materials leave additional Lean hypotheses unknown. The proof leaves fixed single-tone drives and bounds on the number of harmonics independent of size as separate questions. [Manuscript statement and proofs](paper.md) · [Scalar conventions](upper-bound.md#scalar-conventions)

### File access and checker status

The original lookup and the review recheck on December 6, 2026, each retrieved the public task listing with HTTP 200. Anonymous reads of `instruction.md`, `environment/task/task.md`, `tests/verifier/check.py`, and `task.toml` each returned HTTP 401 on both attempts. The recheck used anonymous HTTPS requests. The exact Lean statement, formal hypotheses and required submission format remain unverified, and the official checker is unrun. The local Python results reproduce finite instances of the mathematical argument. [Public tree API](https://huggingface.co/api/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005156) · [Official package](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-005156) · [Original access log](notes/evidence-log.md)

