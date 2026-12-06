# A sharp linear frequency threshold for exact Floquet logarithms

Qiwei Zhang

## Abstract

Consider finite-dimensional quantum systems of $N$ sites with fixed body bound $k\ge2$, per-site driving strength at most $J$, and period $T$. A uniform support-size-weighted bound for an exact Hermitian Floquet Hamiltonian of every drive with frequency $\omega=1/T\ge Jf(N)$ holds for all sufficiently large $N$ if and only if $f(N)\ge N/\pi$ eventually. In angular frequency $\Omega=2\pi/T$, the sharp threshold is $\Omega=2NJ$, the largest instantaneous spectral diameter permitted by the per-site budget after removing the scalar term. For each $x=NJT>\pi$, we construct smooth nearest-neighbor qubit drives whose propagators approach an on-site rotation while every Hermitian logarithm branch gives a Floquet Hamiltonian with unweighted per-site interaction strength at least $(\pi-O(N^{-1}))/T$. One explicit construction uses polynomially many pulse intervals and gives a specified splitting angle $\exp[-\Theta_x(N\log N)]$ at fixed $x$. A further construction with identical static on-site fields gives a weighted lower bound proportional to $J\sqrt N$ while the normalized per-site derivatives of its perturbation tend to zero at every fixed order. For $x\le\pi$, the angular clearance from the logarithm branch cut and the propagator approximation error both track the integrated multi-site strength, which gives a uniform bound through the endpoint. The obstruction rules out the sublinear threshold in the public formulation of Physics Commons PC-005156.

## 1. Setup and result

Use units with $\hbar=1$. Each of the $N$ sites has a finite-dimensional Hilbert space. An operator supported on $X$ acts as the identity on the sites outside $X$. A time-periodic Hamiltonian $H(t)=\sum_X h_X(t)$ has body bound $k$ and per-site strength at most $J$ if

$$
|X|\le k \ \text{for every nonzero }h_X,\qquad
\sup_{i,t}\sum_{X\ni i}\|h_X(t)\|\le J.
$$

Here $\|\cdot\|$ is the operator norm, and the support terms are integrable over a period. Taking their Hermitian parts preserves the Hamiltonian and the strength bound. The scalar term on the empty support is exempt from the budget. Write $H_*(t)$ for the drive with that term removed. The scalar shifts the spectrum without changing its diameter, and

$$
\lambda_{\max}(H_*(t))-\lambda_{\min}(H_*(t))
\le 2\|H_*(t)\|
\le 2\sum_{X\ne\varnothing}\|h_X(t)\|
\le 2NJ .
$$

The last inequality sums the budgets over all sites, counting every nonempty support at least once. The qubit field $J\sum_i Z_i$ attains the cap. We use the frequency $\omega=1/T$ and angular frequency $\Omega=2\pi/T$, so the threshold $NJT=\pi$ is $\Omega=2NJ$. Individual drives may have smaller instantaneous spectral diameters. The threshold concerns a worst-case guarantee for exact logarithms. Heating rates are outside this criterion.

Let $U(T)$ be the time-ordered propagator over one period. For a Hermitian operator $A$, define

$$
\mathcal L_\kappa(A)
=\inf_{A=\sum_X A_X}\ \max_i\sum_{X\ni i} e^{\kappa|X|}\|A_X\|,
\qquad
\Lambda_\kappa(U)=\inf_{A=A^\dagger,\ e^{-iA}=U}\mathcal L_\kappa(A).
$$

The infimum in $\mathcal L_\kappa$ is over all supports and decompositions. We assign scalars to the empty support at zero cost, so $\Lambda_\kappa(e^{i\phi}U)=\Lambda_\kappa(U)$. Taking Hermitian parts shows that the infimum is the same with Hermitian support terms. For a Floquet Hamiltonian $K$, set $A=TK$, so that $\mathcal L_\kappa(A)=T\mathcal L_\kappa(K)$. At $\kappa=0$ these norms measure unweighted per-site strength.

Theorem 1 also holds with the matched convention that both the drive and the logarithm decomposition use only nonempty supports. The upper-bound proof for $H_*$ gives such a decomposition, and the lower-bound drives already use only nonempty supports. The asymmetric convention that allows an unbudgeted scalar drive while requiring the logarithm to use only nonempty supports fails even at high frequency. The drive $H(t)=(\pi/T)I$ then gives $U(T)=-I$, and every Hermitian $K$ with $e^{-iTK}=-I$ has $\|K\|\ge\pi/T$. Summing the per-site budgets for a nonempty-support decomposition gives $\|K\|\le N\mathcal L_0(K)$ under that convention. Thus the required cost is at least $\pi/(NT)$, which diverges as $T$ tends to zero at fixed $N$ and $J$. [Appendix A](upper-bound.md)

The public formulation of Physics Commons PC-005156 asks whether there are $f(N)=o(N)$ and constants $C,\kappa>0$ such that every drive with $\omega\ge Jf(N)$ admits an exact Hermitian $K$ with $e^{-iTK}=U(T)$ and weighted per-site strength at most $CJ$. The worst-case quantifier is over drives and the search for a generator ranges over all Hermitian logarithm branches. [Physics Commons problem statement](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156)

**Verification scope.** The public catalogue describes an affirmative Lean milestone, a target for formal verification whose description establishes neither a proof nor any extra assumptions. The results here address the publicly stated question. The protected task and checker files returned HTTP 401, so alignment with the formal package remains unverified and the official checker was unrun. [Verification notes](verification.md#official-physics-commons-checker)

**Theorem 1 (sharp uniform frequency threshold).** Fix an integer $k\ge2$ and any function $f:\mathbb N\to\mathbb R$. The following statements are equivalent.

1. There are $C,\kappa>0$ and $N_0$ such that for every $N\ge N_0$, every $J>0$ and $T>0$ with $1/T\ge Jf(N)$, and every drive with body bound $k$ and per-site strength at most $J$, the one-period propagator has an exact Hermitian $K$ with $\mathcal L_\kappa(K)\le CJ$.
2. There is $N_1$ such that $f(N)\ge N/\pi$ for all $N\ge N_1$.

The equivalence holds for the class restricted to nearest-neighbor qubit chains and for the full class. The sufficient constants depend on $k$ alone and are uniform in the on-site dimensions.

For sufficiency, $1/T\ge JN/\pi$ implies $NJT\le\pi$, and the construction in Section 7 gives a decomposition with the stated bound. For necessity, if $0<f(N)<N/\pi$, choose $\pi<x\le\min\{\pi+1,N/f(N)\}$. If $f(N)\le0$, take $x=\pi+1$. In either case $1/T=NJ/x\ge Jf(N)$ and Theorem 2 gives $\mathcal L_\kappa(K)>J(\pi N/(\pi+1)-1)$ for every exact $K$. For sufficiently large $N$ this exceeds $CJ$, however small the difference between $N/\pi$ and $f(N)$.

**Theorem 2 (quantitative obstruction).** Fix $N\ge 2$, $J>0$, and $x>\pi$, and set $T=x/(NJ)$. There exist $b_i>0$ with $\sum_{i=1}^N b_i=\pi$ and $b_{\max}:=\max_i b_i<JT$, and a number $\delta_*>0$, with the following properties. On the qubit chain, $X_i$ and $Z_i$ denote the Pauli matrices at site $i$, and $|0^N\rangle$ and $|1^N\rangle$ are computational-basis product states. Set

$$
A_0=\sum_{i=1}^N b_i Z_i,\qquad
D=e^{-iA_0},\qquad
R=|0^N\rangle\langle1^N|+|1^N\rangle\langle0^N|.
$$

For every $0<\delta<\delta_*$, the unitary $U_\delta=e^{-i\delta R}D$ is the exact one-period propagator of a $C^\infty$ periodic qubit drive with per-site strength at most $J$. Its terms are on single sites and nearest-neighbor bonds of a line. Simultaneously for all $\kappa\ge0$,

$$
e^\kappa(\pi-b_{\max})\le\Lambda_\kappa(U_\delta)
\le e^\kappa(\pi-b_{\max})+e^{\kappa N}\delta.
\tag{1}
$$

In particular, every exact Floquet Hamiltonian satisfies

$$
\mathcal L_0(K)\ge\frac{\pi-b_{\max}}{T}
>J\left(\frac{\pi N}{x}-1\right).
\tag{2}
$$

For fixed $x>\pi$, this lower bound grows linearly in $N$ in units of $J$. Along any sequence $x_N>\pi$ tending to $\pi$, it gives $\mathcal L_0(K)/(NJ)\ge 1-o(1)$.

The lower-bound proof starts with two product states whose eigenphases coincide at $-1$. A small mixing pulse splits them into two cat eigenstates. Equal branch integers on the two cats force an almost $2\pi$ jump in a diagonal expectation across a single-spin flip. Unequal branch integers force a matrix element of order $\pi$ between the two polarized strings. Both witnesses bound every interaction decomposition, and a single-site branch shift attains the lower cost in the small-splitting limit. Sections 2–4 give this argument and prove exact pulse reachability. Sections 5–6 quantify the discontinuity, the stroboscopic signal, and an explicit pulse construction. Section 7 proves sufficiency by controlling the logarithm through a propagator approximation that tracks the strength of the multi-site terms.

Truncated Floquet–Magnus theory gives rigorous control of transient dynamics, and mesoscopic thermalization studies identify extensive frequency scales and rare resonances across Floquet zones. Here the exact generator is the object of the bound, and the resonance is placed deliberately using the one-site angles. [Kuwahara, Mori, and Saito](https://arxiv.org/pdf/1508.05797) · [Morningstar, Huse, and Khemani](https://arxiv.org/pdf/2210.13444)

Zimborás and coauthors proved that a fractal quantum cellular automaton has spatially nonlocal generators on every branch. The construction here uses finite-time, bounded-strength nearest-neighbor Hamiltonians and measures the per-site term strength. For the explicit pulse version, we specialize the five-factor Pauli identity of Clinton, Bausch, and Cubitt and apply it to the folded resonance. [Zimborás, Farrelly, Farkas, and Masanes](https://quantum-journal.org/papers/q-2022-06-29-748/) · [Clinton, Bausch, and Cubitt, Lemma 8](https://arxiv.org/pdf/2003.06886#page=25) · [Further sources](sources.md)

## 2. Resonant product states and logarithm branches

One choice of angles with the required strict strength margin is

$$
\varepsilon=2^{-N}\min\{1,(x-\pi)/\pi\},\qquad
b_i=\frac{\pi(1+\varepsilon 2^{i-1})}{N+\varepsilon(2^N-1)}.
\tag{3}
$$

The angles sum to $\pi$. Since $\pi\varepsilon 2^{N-1}\le (x-\pi)/2$, the largest angle is less than $x/N$. It also satisfies $b_{\max}<3\pi/(2N)$. All subset sums are distinct. Indeed, an equality of two subset sums first requires equality of their cardinalities, because the difference between the two binary-weight corrections is strictly smaller than one in absolute value. The distinct powers of two then give equality of the subsets. The same argument works for arbitrarily small positive $\varepsilon$ satisfying the strength margin.

Index the computational basis by subsets $S$ of $\{1,\ldots,N\}$, with $S$ the set of flipped spins. The eigenvalue of $A_0$ on $|S\rangle$ is

$$
\theta_S=\pi-2\sum_{i\in S} b_i.
$$

All $\theta_S$ for nonempty proper $S$ are distinct and in $[-\pi+2b_{\min},\pi-2b_{\min}]$, where $b_{\min}=\min_i b_i$. The two endpoint phases $\theta_\varnothing=\pi$ and $\theta_{\{1,\ldots,N\}}=-\pi$ give the same eigenvalue $-1$ of $D$. Hence $D$ commutes with $R$. Take $0<\delta<b_{\min}$. The spectrum of $U_\delta$ is simple. Its eigenvectors are the proper nonempty strings $|S\rangle$ together with

$$
|+\rangle=\frac{|0^N\rangle+|1^N\rangle}{\sqrt 2},\qquad
|-\rangle=\frac{|0^N\rangle-|1^N\rangle}{\sqrt 2}.
$$

The cat quasienergy angles are $\pi+\delta$ and $\pi-\delta$ modulo $2\pi$. The distance of each of those angles to $\pi$ on the quasienergy circle is $\delta$, while the proper-string angles have distance at least $2b_{\min}$.

If $e^{-iA}=U_\delta$ for a Hermitian $A$, then $A$ commutes with $U_\delta$. Simplicity gives integer lifts $n_S,n_+,n_-$, with eigenvalues $\theta_S+2\pi n_S$ and $\pi\pm\delta+2\pi n_\pm$, respectively. On the endpoint pair, in order $|0^N\rangle,|1^N\rangle$, the block of $A$ is

$$
\begin{pmatrix}
d & c\\
c & d
\end{pmatrix},
\qquad
d=\pi+\pi(n_++n_-),\qquad
c=\delta+\pi(n_+-n_-).
\tag{4}
$$

Thus all logarithms have equal diagonal expectations on the endpoint strings. The two lift choices in (4) determine whether the resulting obstruction is seen on a full-support matrix element or on a single-spin edge.

## 3. The interaction-norm bound for all branches

Two estimates hold for any decomposition of a Hermitian $A$. First, if $S$ and $S'$ differ by one spin $i$, only terms whose support contains $i$ contribute to the change in diagonal expectation. Second, any term contributing to the matrix element between $|0^N\rangle$ and $|1^N\rangle$ must have full support, since these states are orthogonal at every site. Taking the infimum over decompositions yields

$$
\begin{aligned}
\mathcal L_\kappa(A)
&\ge \frac{e^\kappa}{2}
\left|\langle S'|A|S'\rangle-\langle S|A|S\rangle\right|,\\
\mathcal L_\kappa(A)
&\ge e^{\kappa N}|\langle0^N|A|1^N\rangle|.
\end{aligned}
\tag{5}
$$

If $n_+\ne n_-$, (4) gives $|c|\ge\pi-\delta$. The second estimate in (5) gives $\mathcal L_\kappa(A)\ge e^{\kappa N}(\pi-\delta)\ge e^\kappa(\pi-b_{\max})$. In $K=A/T$ this is a matrix element of magnitude at least $(\pi-\delta)/T$ that must be supplied by full-support terms. At fixed $x>\pi$ it is of order $NJ$.

If $n_+=n_-=n$, then $d=\pi+2\pi n$. View the common diagonal value as the angle $\theta_S$ with an integer lift on each endpoint. The empty string has lift $n$, and the full string has lift $n+1$. Following any monotone path that flips each spin once, the lift must increase by at least one on some edge. If this edge adds site $i$, the baseline angle decreases by $2b_i$. The diagonal expectation therefore increases on that edge by at least $2\pi-2b_i$. The first estimate in (5) gives $\mathcal L_\kappa(A)\ge e^\kappa(\pi-b_{\max})$. The argument includes $N=2$, where the path has just one interior vertex. In this case the witness bounds the sum of interaction strengths incident on the flipped site, and terms on any support containing that site can contribute to the jump. For example, adding $2\pi|1^N\rangle\langle1^N|$ to $A_0$ matches the polarized diagonal angles while preserving the exponential $D$. Adding $\delta R$ then gives an equal-lift logarithm with single-site fields $b_i-2\pi/2^N$ in its Pauli expansion.

To attain the lower bound in the small-splitting limit, choose a site $i_*$ with $b_{i_*}=b_{\max}$. The logarithm

$$
A_*=\pi I+\sum_i b_i Z_i-\pi Z_{i_*}+\delta R
\tag{6}
$$

adds $2\pi$ to the diagonal angle precisely when spin $i_*$ is flipped. The endpoint angles in its diagonal part are both $\pi$. The diagonal part consequently commutes with $R$, and its exponential is $D$. Thus $e^{-iA_*}=U_\delta$. Since $\pi-b_{\max}=\sum_{i\ne i_*}b_i\ge b_i$ for every $i\ne i_*$, (6) has cost at most $e^\kappa(\pi-b_{\max})+e^{\kappa N}\delta$. A convention that assigns scalars to nonempty supports permits distributing $\pi I$ among the $N$ sites at an extra dimensionless cost of at most $\pi e^\kappa/N$. This proves (1) under the stated convention once the drives realizing $U_\delta$ have been constructed.

In the explicit branch $K_*=A_*/T$, the field at $i_*$ has magnitude $(\pi-b_{\max})/T$ and all other fields have magnitude at most $J$. The sole multi-site term in (6) is $\delta R/T$, with weighted cost $e^{\kappa N}\delta/T$. At fixed $x$ and fixed $\kappa$, choose $0<\delta_N<\delta_*(N)$ with $\delta_N=o(e^{-\kappa N}/N)$. Since $T=x/(NJ)$, the order-$NJ$ field at $i_*$ coexists with a multi-site contribution of weighted cost $o(J)$.

## 4. Exact synthesis within the remaining time

The on-site rotation $D$ requires time strictly less than $T$ because $b_{\max}<JT$. The point requiring care is to realize the exact unitary $e^{-i\delta R}$ with bounded short pulses. The following elementary finite-dimensional argument gives this for all sufficiently small positive $\delta$.

**Lemma 3 (local reachability in arbitrarily short time).** Suppose a finite set $\mathcal S$ of operators in $\mathfrak{su}(q)$ generates that real Lie algebra. Suppose each $e^{tS}$, $S\in\mathcal S$, is available with time cost $|t|/J$. For every time $\tau>0$, the set of finite pulse words of total time less than $\tau$ contains a neighborhood of the identity in $\mathrm{SU}(q)$.

Let $m=q^2-1$ and $\eta=J\tau/(4m)$. Form the real linear span of $\operatorname{Ad}_{W}S$ for $S\in\mathcal S$ and words $W$ of total dimensionless pulse length less than $\eta$. This span is closed. For any finite list $S_0,S_1,\ldots,S_r$ from $\mathcal S$, the mixed derivative at the origin of

$$
(t_1,\ldots,t_r)\longmapsto
\operatorname{Ad}_{e^{t_1S_1}\cdots e^{t_rS_r}}S_0
$$

belongs to the span, since the map takes values there near the origin. The derivative equals $\operatorname{ad}_{S_1}\cdots\operatorname{ad}_{S_r}S_0$, with $\operatorname{ad}_X Y=[X,Y]$. Such iterated brackets span the Lie algebra generated by $\mathcal S$. Indeed their span is closed under brackets by induction on the number of brackets in the first factor, using the Jacobi identity. Therefore choose a real basis of $\mathfrak{su}(q)$ of the form $\operatorname{Ad}_{W_j}S_j$ with each word length below $\eta$.

Consider the map

$$
(u_1,\ldots,u_m)\longmapsto \prod_{j=1}^m W_j e^{u_j S_j}W_j^{-1}.
$$

It takes the origin to the identity and its derivative there maps the coordinate directions onto the chosen basis. By the inverse function theorem it maps a neighborhood of the origin diffeomorphically onto a neighborhood of the identity. Shrink its domain so that $\sum_j |u_j|<J\tau/2$. The travel cost of all $W_j$ and $W_j^{-1}$ together is less than $2m\eta/J=\tau/2$, so every unitary in the image takes total time less than $\tau$. The parameters may have either sign. This proves the lemma.

**Nearest-neighbor generators.** For the qubit chain, take $\mathcal S$ to consist of $-i$ times each one-site Pauli and each product of two nonidentity Pauli operators on a nearest-neighbor bond. A single pulse at a time meets the site bound at amplitude $\pm J$. The Lie algebra generated is $\mathfrak{su}(2^N)$. To see this, induct on the initial chain length $r$. The one-site assertion is immediate. Assume all traceless skew-Hermitian Pauli strings on sites $1,\ldots,r$ are generated. For any Pauli string $P$ on sites $1,\ldots,r-1$ and any nonidentity Pauli factors $\sigma,\tau$ on sites $r,r+1$, choose distinct one-site Paulis $\alpha,\beta$ with $\alpha\beta$ proportional to $\sigma$. The commutator of $-iP\otimes\alpha\otimes I$ and $-iI^{\otimes(r-1)}\otimes\beta\otimes\tau$ gives a nonzero real multiple of $-iP\otimes\sigma\otimes\tau$. To obtain $-iP\otimes I\otimes\tau$, take the commutator of two strings with the same nonidentity factor at site $r$ and distinct factors at $r+1$ whose product is proportional to $\tau$. Use $P$ on the first $r-1$ sites for the first string and identities there for the second. The first string has just been generated and the second is an allowed bond generator. All remaining strings have the identity at $r+1$ and are available by induction. This produces the traceless Pauli basis on the full chain.

**Smooth waveform.** Choose $t_0$ strictly between $b_{\max}/J$ and $T$. On $(0,t_0)$ take $H(t)=p(t)A_0$ for a smooth nonnegative compactly supported $p$ with $\int_0^{t_0}p(t)\,dt=1$ and $\max p<J/b_{\max}$. Such a function is obtained by normalizing a smooth cutoff that is one except on a short region near the two ends, with integral above $b_{\max}/J$. This pulse realizes $D$ and meets the local strength bound. Set $\tau=T-t_0$ and apply Lemma 3 with time $\tau/2$. Since $R$ is Hermitian and traceless, the curve $e^{-i\delta R}$ lies in the reachable neighborhood for $|\delta|$ sufficiently small.

For a constant pulse producing $e^{tS}$, choose a smooth nonnegative shape $g$ compactly supported in $(0,1)$ with $g\le1$ and $\beta=\int_0^1 g(s)\,ds>1/2$. Apply the signed amplitude $Jg$ rescaled to an interval of duration $|t|/(J\beta)$. Its signed time integral is $t$ along the same generator and the propagator is unchanged. The time overhead is the factor $1/\beta<2$. Consequently all smoothed pulses fit in $(t_0,T)$. Apply the pulses so their product is $e^{-i\delta R}$, and set $H=0$ in the unused time. The waveform extends smoothly across the endpoints of the period. Taking $\delta_*$ small enough that $\delta_* \le b_{\min}$ completes the realization and the proof of Theorem 2.

## 5. Discontinuity and stroboscopic effects

The example separates proximity of the one-period unitary from proximity of its exact static descriptions. For fixed $N$, angles, and $\kappa$, (1) gives the one-sided limit

$$
\lim_{\delta\downarrow0}\Lambda_\kappa(U_\delta)
=e^\kappa(\pi-b_{\max}).
\tag{7}
$$

The on-site decomposition gives $\Lambda_\kappa(D)\le e^\kappa b_{\max}$. For $N\ge3$ this is an equality. Let $i$ have $b_i=b_{\max}$ and choose two proper nonempty strings differing exactly at $i$. These strings remain simple eigenvectors of $D$. Any Hermitian logarithm has diagonal angles on this pair separated by $-2b_i$ modulo $2\pi$. Since (3) gives $b_{\max}<\pi/2$ for $N\ge3$, the edge estimate (5) proves the matching lower bound.

For $N\ge3$ the limiting value at the split propagators exceeds the value at $D$. Their ratio $(\pi-b_{\max})/b_{\max}$ grows linearly in $N$. The sequence chosen after (6) also gives $\Lambda_\kappa(U_{\delta_N})\to\pi e^\kappa$ as $N\to\infty$.

Each propagator in the family is at operator norm distance $2\sin(\delta/2)$ from $D$. The operator-norm distance from $A_0$ to the set of **all** dimensionless exact logarithms of $U_\delta$ is

$$
\inf_{A=A^\dagger,\ e^{-iA}=U_\delta}\|A-A_0\|
=\sqrt{\pi^2+(\pi-\delta)^2}.
\tag{8}
$$

On the endpoint pair the difference is $dI+c\sigma_x-\pi\sigma_z$, of norm $|d|+\sqrt{\pi^2+c^2}$. For $d\ne0$ this is at least $2\pi$. For $d=0$, (4) shows $n_+-n_-$ is odd and $|c|\ge\pi-\delta$. Setting $n_+=-1$, $n_-=0$ and keeping the unsplit lifts on all proper strings attains (8).

The size of the drive effect depends on the observation time. For every integer $\ell\ge0$, commutativity gives

$$
\|U_\delta^\ell-D^\ell\|=2|\sin(\ell\delta/2)|\le\ell\delta.
$$

Starting in $|0^N\rangle$, a measurement of $Z_1$ after $\ell$ periods has expectation $\cos(2\ell\delta)$ under $U_\delta$ and $1$ under $D$. The difference is $2\sin^2(\ell\delta)$, so the first time it reaches any fixed contrast strictly between $0$ and $2$ is $\Theta(1/\delta)$ periods as $\delta\downarrow0$. Taking $\ell$ nearest to $\pi/(2\delta)$ makes the first expectation at most $-\cos\delta$. An arbitrarily accurate one-period on-site approximation can therefore coexist with an order-one error in this observable at time of order $T/\delta$. Section 4 gives no quantitative bound on the reachable splitting, while the next section specifies it for a second family.

**Finite-volume stability.** For fixed $N,\kappa,\delta$ and $0\le B<e^\kappa(\pi-b_{\max})$, there is an open operator-norm neighborhood of $U_\delta$ every unitary in which has $\Lambda_\kappa>B$. To prove this, combine terms with the same support and take them Hermitian. The set of tuples of nonempty-support terms of total per-site cost at most $B$ is closed and bounded in a finite-dimensional space, since $\|A_X\|\le B e^{-\kappa|X|}$ for each nonempty $X$. For a fixed $A$, a sequence of decompositions with bounded cost has bounded nonempty components and bounded scalar component because their sum is fixed. Hence the infimum in $\mathcal L_\kappa(A)$ is attained. For exponentiation, a scalar component can be reduced modulo $2\pi$ to $[-\pi,\pi]$ at zero cost. Consequently the set of unitaries representable with cost at most $B$ is compact. It equals $\{U:\Lambda_\kappa(U)\le B\}$ by taking a sequence of decompositions, reducing the scalar modulo $2\pi$, and extracting a convergent subsequence. Theorem 2 excludes $U_\delta$ from this compact set. The stability radius may depend on $N$ and $\delta$.

**Finite Fourier series.** The obstruction holds also when every waveform is a trigonometric polynomial. Convolve each term $h_X$ of the smooth periodic drive with the same normalized Fejér kernel on the time circle. The result is a Hermitian trigonometric polynomial on $X$ and the local strength bound is preserved by positivity of the kernel and the triangle inequality. At fixed $N$ the smoothed Hamiltonians converge uniformly to the original $H$, so their propagators converge in operator norm by the Duhamel estimate $\|U_1(T)-U_2(T)\|\le\int_0^T\|H_1(t)-H_2(t)\|\,dt$. For any $B<\pi-b_{\max}$, finite-volume stability at $\kappa=0$ gives a Fourier polynomial drive with $\Lambda_0>B$ and hence $\Lambda_\kappa>e^\kappa B$ for every $\kappa\ge0$. The Fourier degree in this argument can depend on the volume and the desired cost bound.

## 6. Explicit pulses and a quantitative splitting

**Proposition 4 (polynomial pulse count).** With the angles in (3), write $F=X_1\cdots X_N$ and $d=\lceil\log_2(N-1)\rceil$. For each $x>\pi$ define the positive parameters

$$
g_N=\frac{2\varepsilon}{N+1},\qquad
\rho=\min\left\{\frac18,\frac{x-\pi}{16N5^d}\right\},\qquad
\delta_N=\min\left\{\frac{g_N}{8N},\,4\left(\frac{\rho}{4}\right)^{2^d}\right\}.
\tag{9}
$$

For every $0<\delta\le\delta_N$, there is a smooth drive with one on-site-field interval and at most $5^d$ nearest-neighbor Pauli pulse intervals giving $V_\delta=e^{-i\delta F}D$. It obeys the same per-site strength bound $J$ and satisfies

$$
\Lambda_\kappa(V_\delta)\ge e^\kappa\left(\pi-b_{\max}-\frac{1}{4N}\right)
\quad\text{for every }\kappa\ge0.
\tag{10}
$$

For fixed $x>\pi$, the specified angle obeys $\delta_N=\exp[-\Theta_x(N\log N)]$. The exact five-factor rotation of an anticommuting Pauli pair uses angles of magnitude at most $2\sqrt{|\gamma|}$ for target angle $\gamma$. Split a Pauli product across two contiguous supports sharing one site, and bisect the number of bonds at each recursion. The word has depth at most $d$ and ends in one-site or nearest-neighbor bond pulses. Formula (9) bounds each final pulse angle by $\rho$, allowing the constant pulses and their smooth replacements to fit in the reserved time. [Appendix B on exact synthesis and the splitting estimate](constructive.md)

This drive mixes every complementary pair $|S\rangle,|\bar S\rangle$. The polarized pair has the same split cat eigenstates as in Theorem 2. In other blocks the admixture probability is at most $\delta^2/g_N^2$. A logarithm with $\mathcal L_0(A)\le\pi$ has spectral diameter at most $2\pi N$. Consequently those small admixtures and the quasienergy shifts change the branch-lift estimates by less than $1/(4N)$, leaving the single-spin and full-support witnesses effective. [Appendix B on the spectral estimates](constructive.md#a-lower-bound-for-every-logarithm-branch)

For this family the polarized pair gives the same $Z_1$ signal. At $\delta=\delta_N$, the first time to fixed contrast in this stroboscopic comparison is $\exp[\Theta_x(N\log N)]$ periods. The per-period operator-norm distance from $D$ is $2\sin(\delta_N/2)$. Appendix B gives an explicit sufficient propagator-norm stability radius of scale $\exp[-\Theta_x(N\log N)]$ at this splitting. Its proof guarantees stability within that ball and leaves open the full range of perturbations that preserve the lower bound. [Appendix B on observation scales and stability](constructive.md#pulse-and-observation-scales) · [Finite-precision pulse replay](verification.md#reproduce-the-constructive-pulse-words)

### 6.1. Homogeneous fields with bounded time derivatives

**Proposition 5 (weighted obstruction with identical static fields).** Fix $N\ge4$, $J>0$, and $x>\pi$, and take $T=x/(NJ)$. There is a smooth $T$-periodic drive $H(t)=H_0+Q(t)$ with $H_0=(\pi J/x)\sum_i Z_i$, one-site and nearest-neighbor terms, and per-site strength at most $J$. Its exact period map is $U=D e^{-i\delta_N F}$ with $D=e^{-iTH_0}$, $F=X_1\cdots X_N$, and $\delta_N>0$. Every exact Hermitian Floquet Hamiltonian satisfies

$$
\mathcal L_\kappa(K)\ge\frac{J\sqrt N}{x\sqrt{M_\kappa}},
\qquad M_\kappa=\sup_{m\in\mathbb N,\ m\ge1}m e^{-\kappa m},\qquad \kappa>0.
\tag{11}
$$

The perturbation has a decomposition $Q(t)=\sum_X Q_X(t)$ for which $J^{-r-1}\sup_{t,i}\sum_{X\ni i}\|\partial_t^r Q_X(t)\|\to0$ as $N\to\infty$ for each fixed integer $r\ge0$. This convergence is uniform in $J>0$ and $x\in(\pi,\pi+1]$. To realize the map, synthesize the Pauli rotation in the interaction picture of $H_0$. A word of at most $L=5^{\lceil\log_2(N-1)\rceil}$ rotations fits into slots of width $T/L$. Pulse strengths are bounded by $J(1-\pi/x)e^{-(\log N)^2}$. The amplitude factor $e^{-(\log N)^2}$ dominates the polynomial growth in $N$ from differentiating the rescaled smooth bumps any fixed number of times. The rotations back to the physical frame preserve locality. The specified splitting is $\delta_N=\exp[-\Theta_x(N(\log N)^2)]$ at fixed $x$. [Supplement C on exact synthesis and derivative estimates](homogeneous.md#c3-exact-pulse-synthesis-and-derivative-estimates)

The polarized cat eigenvalues are simple even though other eigenvalues can be degenerate. Thus every Hermitian logarithm $A=TK$ has matching diagonal expectations on the polarized strings. Along the path $s_j=1^j0^{N-j}$, the imaginary parts of $\langle s_{j-1}|i[A,X_j]|s_j\rangle$ are the successive diagonal differences of $A$, so they telescope to zero. The exact Heisenberg increments $U^\dagger X_jU-X_j$ have imaginary part $\sin(2\pi/N)\cos(2\delta_N)\ge2/N$ on the same edges. For a decomposition of $A$ with weighted per-site cost $b$, only pairs of overlapping supports enter the double commutator with $X_j$. Summing these pairs gives $\|[A,[A,X_j]]\|\le4M_\kappa b^2$. The Heisenberg Taylor remainder is at most half this norm. Averaging the increments along the path therefore gives $2/N\le2M_\kappa b^2$. Taking the infimum and dividing by $T$ proves (11). [Supplement C on the all-branch lower bound](homogeneous.md#c2-the-lower-bound-for-every-logarithm)

The weighted threshold in Theorem 1 remains sharp under any finite list of prescribed positive normalized per-site derivative bounds at fixed orders $r\ge1$. When $f(N)<N/\pi$ on infinitely many sizes, choose $x_N\in(\pi,\pi+1]$ with $NJ/x_N\ge Jf(N)$ as in Section 1. The uniform derivative estimates meet the prescribed bounds for all sufficiently large such sizes, and (11) grows at least as $J\sqrt N/((\pi+1)\sqrt{M_\kappa})$ for each fixed $\kappa>0$. Sufficiency follows from Section 7. The construction bounds each fixed derivative order independently, with constants that can depend on the order. [Supplement C](homogeneous.md)

## 7. Uniform upper bound at and below $NJT=\pi$

Remove the scalar term of the drive and write $U_*(T)$ for the resulting propagator. Set

$$
b_X=\int_0^T\|h_X(t)\|\,dt,\qquad
b_{\mathrm{on}}=\sum_{|X|=1}b_X,\qquad
q=\sum_{|X|\ge 2}b_X .
$$

Every multi-site term is counted at least twice in the sum of the site budgets, so $b_{\mathrm{on}}+2q\le x$. The integrated operator norm of the scalar-free generator is at most $b_{\mathrm{on}}+q\le x-q$. Each propagator eigenangle has a representative of magnitude at most the integrated operator norm. This follows by evolving one of its eigenvectors on the real unit sphere and bounding the geodesic distance between the initial and final vectors by the length of that trajectory. Thus for $q>0$ the spectrum of $U_*(T)$ has angular distance at least $q$ from $-1$, including when $x=\pi$. Take $A=i\operatorname{Log} U_*(T)$ on the principal branch. For $q=0$ take the sum of the separate on-site lifts, each of norm at most $b_{\{i\}}$. Reinstating the time-integrated scalar as an empty-support term gives the branch for the original propagator.

To bound the weighted norm when $q>0$, let $\mathcal U(z)$ be the period propagator of the scalar-free Hamiltonian multiplied by a complex parameter $z$. Use the sum $A_{\mathrm{on}}(z)$ of exact on-site logarithms and add the interaction-containing Taylor coefficients $A_m$ of $i\log\mathcal U(z)$ through $M=\lfloor cN\rfloor$, with $c=(16\pi k)^{-1}$. Near zero this gives

$$
B_M(z)=A_{\mathrm{on}}(z)+\sum_{m=1}^{M} z^m A_m .
$$

Each $A_m$ is a sum of connected words on at most $km$ sites, since disjoint sets of supports factor in the propagator and add in the formal logarithm. To bound the global norm, root each connected word at a multi-site label. Summing the rooted tree over the other labels contributes a factor at most $kJT$ for each edge, and the root sum contributes $q$. The bound is $\|A_m\|\le q\,m(2kmJT)^{m-1}$. Rooting at a support that contains a specified site gives the corresponding per-site estimate with $JT$ in place of $q$. Including the weights and summing through $M$ bounds the contribution of $B_M(1)/T$ by a constant times $J$ for $\kappa=c\log(2)/2$. The global estimate gives $\|\sum_{m\le M}A_m\|\le 3q/2$, so $\|B_M(1)\|\le\pi-q/2$. [Connected expansion and constants](upper-bound.md#connected-coefficients-involving-interactions)

For $M\ge1$, take $r=2\pi/x\ge2$. Each one-site action on $|z|\le r$ is at most $rJT=2\pi/N\le1/(8k)$, which defines the on-site logarithms by their analytic series at the identity. On $|z|=r$, compare $\mathcal U(z)$ and $e^{-iB_M(z)}$ with the exact on-site propagator. The Duhamel estimate for the first difference and the exponential difference formula for the second each give an operator-norm bound of order $r q$ with universal constants. The two full propagators agree through degree $M$ at $z=0$. Applying the maximum-modulus principle to their difference divided by $z^{M+1}$ gives

$$
\big\|\mathcal U(1)-e^{-iB_M(1)}\big\|\le C_0 q\,r^{-M}
$$

with a universal constant $C_0$. At real scale $z=1$ both unitaries have angular clearance at least $q/2$ from the branch cut. The integral for the principal matrix logarithm and the resolvent identity bound their logarithm difference by their propagator difference times $\pi/\sin(q/2)$. The $q$ in the propagator error cancels this inverse-clearance factor, giving

$$
\big\|i\operatorname{Log}U_*(T)-B_M(1)\big\|\le \pi^2 C_0 r^{-M}.
$$

This is uniform as $q$ tends to zero at $x=\pi$. Assign the difference to a single full-support term. For $M\ge1$, its weighted cost after division by $T$ is $O(JN e^{-\kappa N})$, using $1/(rT)=NJ/(2\pi)$ for one factor of $r^{-1}$ and $r\ge2$ for the remaining factors. For $M=0$, the angle bound gives a cost of at most $e^{\kappa N}NJ$ with $N$ bounded in terms of $k$. This completes the sufficient bound with constants depending only on $k$. [Full upper-bound proof and branch choice](upper-bound.md)

## 8. Scope

For $k=1$ the drive factors into on-site evolutions at every frequency. The sum of the on-site lifts furnished by the angle bound has $\mathcal L_\kappa(K)\le e^\kappa J$ after division by $T$, with the scalar phase restored on the empty support. The threshold of Theorem 1 applies to the class containing two-body drives.

The two estimates (5) use only the allowed supports. They apply even when the logarithm's terms span arbitrary distances or depend on the entire drive. Theorem 1 gives a sharp guarantee uniform over drives. Below the threshold the cost is drive-dependent, as the on-site case illustrates. The resonance witnesses establish a norm cost for exact one-period equality and leave generic thermalization and operator spreading open. Accurate truncated or prethermal approximations can coexist with this cost.

The constructions of Theorem 2 and Proposition 4 use $N$-dependent angles, with the exponentially small binary parameter (3) separating proper-string phases. They give the linear lower bound in the unweighted interaction norm. The reachability argument gives no quantitative pulse count or splitting. Proposition 4 uses polynomially many pulse intervals whose widths can shrink even relative to the period. Proposition 5 attains a divergent lower bound for every fixed positive weight exponent with identical static fields. It sets a common resonant on-site angle $\pi/N$ and addresses selected bonds in a size-dependent sequence with small pulse areas. As $x$ approaches $\pi$, the shrinking strength margin further reduces the specified splitting. [Supplement C on resonance and observation time](homogeneous.md#c4-resonance-and-observation-time)

The homogeneous construction controls each fixed time derivative by reducing pulse amplitudes as $N$ grows. Its nonzero smooth pulses have infinitely many harmonics, and the Fourier-polynomial construction in Section 5 allows the degree to grow with $N$. Whether the same obstruction holds under a fixed harmonic cutoff, including a single sinusoidal drive term, remains open here.

The verification notes reproduce the spectral, branch, and Lie-algebra calculations, replay the pulse words, and test the endpoint estimates on finite instances. [Computational checks](verification.md)

