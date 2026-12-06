# Supplement C. Homogeneous on-site fields and bounded time derivatives

[Main manuscript](paper.md) · [Constructive pulse supplement](constructive.md)

## C.1. Statement

Fix $N\ge 4$, $J>0$, and $x>\pi$, and take $T=x/(NJ)$. Let $X_i,Y_i,Z_i$ be the Pauli matrices at site $i$ of an open qubit chain. Define

$$
H_0=\frac{\pi J}{x}\sum_{i=1}^N Z_i,\qquad
D=e^{-iTH_0},\qquad F=\prod_{i=1}^N X_i.
$$

For each $0<\delta\le\delta_N$, there is a smooth, $T$-periodic one-site and nearest-neighbor drive $H(t)=H_0+Q(t)$ of per-site strength at most $J$ with exact one-period propagator $U=D e^{-i\delta F}$. The construction below specifies $\delta_N>0$ with $\log(1/\delta_N)=\Theta_x(N(\log N)^2)$ as $N$ grows at fixed $x$. Its decomposition $Q(t)=\sum_X Q_X(t)$ obeys

$$
\sup_{t,i}\sum_{X\ni i}\frac{\|\partial_t^r Q_X(t)\|}{J^{r+1}}
\longrightarrow 0
\quad\text{as }N\longrightarrow\infty
\tag{C.1}
$$

for every fixed integer $r\ge 0$, with a bound uniform in $N$ and $J$ at fixed $x,r$. Every exact Hermitian Floquet Hamiltonian $K$ with $e^{-iTK}=U$ satisfies, for every $\kappa>0$,

$$
\mathcal L_\kappa(K)\ge \frac{J\sqrt N}{x\sqrt{M_\kappa}},\qquad
M_\kappa=\sup_{m\in\mathbb N,\ m\ge1} m e^{-\kappa m}.
\tag{C.2}
$$

Here $\mathcal L_\kappa(B)$ is the infimum over decompositions $B=\sum_X B_X$ of $\max_i\sum_{X\ni i}e^{\kappa|X|}\|B_X\|$. The terms of a logarithm may have arbitrary supports, the norm is the operator norm, and a scalar on the empty support has zero cost.

## C.2. The lower bound for every logarithm

Write $\bar s$ for the bitwise complement of a computational-basis string $s$, and $|s|$ for its number of ones. The span of $|s\rangle,|\bar s\rangle$ is invariant under both $D$ and $F$. In that ordered basis the block of $U$ is $e^{-i\theta_s\sigma_z}e^{-i\delta\sigma_x}$, where $\theta_s=\pi-2\pi|s|/N$, and $\sigma_x,\sigma_z$ act on the two-dimensional block. Its determinant is one and its half-trace is $\cos\delta\cos\theta_s$, so the eigenvalues are $e^{\pm i\psi_s}$ with

$$
\psi_s=\arccos(\cos\delta\cos\theta_s).
\tag{C.3}
$$

Take $0<\delta\le1/8$. As a function of $|\theta_s|\in[0,\pi]$, $\psi_s$ is strictly increasing and lies in $[\delta,\pi-\delta]$. Only the polarized pair $|0^N\rangle,|1^N\rangle$ has $|\theta_s|=\pi$. Its eigenvalues are simple in the full spectrum. They are $-e^{\mp i\delta}$ on the symmetric and antisymmetric cats, respectively. Appendix B uses the same signed rotation $e^{-i\delta F}$ and the product $e^{-i\delta F}D$, with $D$ applied first. Placing $D$ on the left here reverses the sign of the $\sigma_y$ coefficient in the Pauli axis of a general block and gives the same trace formula (C.3). Any Hermitian $A$ with $e^{-iA}=U$ commutes with $U$. The two cat vectors are therefore eigenvectors of $A$, regardless of its action in other eigenspaces, and

$$
\langle0^N|A|0^N\rangle=\langle1^N|A|1^N\rangle.
\tag{C.4}
$$

For $0\le j\le N$, let $s_j$ have ones at the first $j$ sites and zeros elsewhere. The operator $X_j$ interchanges $|s_{j-1}\rangle$ and $|s_j\rangle$. Thus (C.4) implies

$$
\sum_{j=1}^N\operatorname{Im}\langle s_{j-1}|i[A,X_j]|s_j\rangle=0,
\tag{C.5}
$$

because each summand is the diagonal expectation of $A$ at $s_{j-1}$ minus its expectation at $s_j$. Put $a=2\pi/N$. We have $D^\dagger X_jD=\cos a\,X_j-\sin a\,Y_j$. Conjugation by $e^{i\delta F}$ leaves $X_j$ fixed. Since $F$ anticommutes with $Y_j$, it sends $Y_j$ to $\cos(2\delta)Y_j+i\sin(2\delta)FY_j$. The product $FY_j$ is diagonal on site $j$ and its matrix element from $s_j$ to $s_{j-1}$ vanishes. Hence

$$
\operatorname{Im}\langle s_{j-1}|(U^\dagger X_jU-X_j)|s_j\rangle
=\sin(2\pi/N)\cos(2\delta).
\tag{C.6}
$$

For any fixed decomposition $A=\sum_X A_X$, write $b_\kappa=\max_i\sum_{X\ni i}e^{\kappa|X|}\|A_X\|$ and $b_0=\max_i\sum_{X\ni i}\|A_X\|$. If $[A_Y,[A_X,X_j]]$ is nonzero, then $j\in X$ and $Y\cap X\ne\varnothing$. The scalar term contributes nothing. Consequently

$$
\begin{aligned}
\|[A,[A,X_j]]\|
&\le 4\sum_{X\ni j}\|A_X\|\sum_{Y:Y\cap X\ne\varnothing}\|A_Y\|\\
&\le 4b_0\sum_{X\ni j}|X|\|A_X\|
\le 4M_\kappa b_\kappa^2.
\end{aligned}
\tag{C.7}
$$

Differentiate $e^{itA}X_je^{-itA}$ twice and integrate with weight $1-t$ over $[0,1]$. Unitary conjugation preserves the norm of the second derivative, giving

$$
\|U^\dagger X_jU-X_j-i[A,X_j]\|
\le \tfrac12\|[A,[A,X_j]]\|.
\tag{C.8}
$$

Equations (C.5)–(C.8) give $\sin(2\pi/N)\cos(2\delta)\le 2M_\kappa b_\kappa^2$. For $N\ge4$ and $0<\delta\le1/8$, the left side is at least $2/N$, by $\sin u\ge2u/\pi$ on $[0,\pi/2]$ and $\cos(2\delta)\ge1/2$. Taking the infimum over decompositions of $A=TK$ proves (C.2). This proof allows arbitrary logarithm branches and arbitrary mixing within the degenerate eigenspaces away from the polarized pair. At $\kappa=0$, using $|X|\le N$ in (C.7) gives the lower bound $\mathcal L_0(K)\ge J/x$ from the same estimate. The linear unweighted obstruction in the main manuscript comes from a separate drive.

## C.3. Exact pulse synthesis and derivative estimates

Let $d=\lceil\log_2(N-1)\rceil$, $L=5^d$, and $\tau=T/L$. Fix a nonnegative $g\in C_c^\infty(0,1)$ with $\int_0^1g=1$, and a constant $G\ge\|g\|_\infty$. Define

$$
\rho_N=\min\left\{\frac18,\frac{J(1-\pi/x)\tau}{G}e^{-(\log N)^2}\right\},\qquad
\delta_N=4(\rho_N/4)^{2^d}.
\tag{C.9}
$$

Here and below $\log$ denotes the natural logarithm. With $x$ fixed, $(N-1)\le2^d<2(N-1)$ and $L=O(N^{\log_2 5})$. In particular, $\log(4/\rho_N)=(\log N)^2+O_x(\log N)$ for the fixed bump and $G$, which gives the stated splitting scale. Also $0<\delta_N\le\rho_N\le1/8$.

To obtain the pulse angles, use a small-angle specialization of the depth-five identity of Clinton, Bausch, and Cubitt. In the convention $R_P(t)=e^{-itP}$, take Hermitian anticommuting Pauli strings $P,Q$ with $PQ=iW$. For $|\gamma|\le1/4$, set $\beta=\arcsin\sqrt{|\sin\gamma|}$, $a=\tfrac12\operatorname{sgn}(\gamma)\beta$, and $u=-\tfrac12\arctan(\cos(2a)\tan\beta)$. The product below uses the target time $-\gamma$ in the source's $e^{itW}$ convention. [Clinton, Bausch, and Cubitt, Lemma 8 and Eq. (46)](https://arxiv.org/pdf/2003.06886#page=25)

$$
R_W(\gamma)=R_Q(u)R_P(a)R_Q(\beta)R_P(-a)R_Q(u).
\tag{C.10}
$$

Indeed, the middle conjugation sends $Q$ to $\cos(2a)Q+\sin(2a)W$, and the two outer factors cancel the $Q$ coefficient without changing the $W$ coefficient because $QW=-WQ$. The resulting $-iW$ coefficient is $\sin(2a)\sin\beta=\sin\gamma$. The scalar coefficient is $\sqrt{1-\sin^2(2a)\sin^2\beta}=\cos\gamma$, with the positive sign fixed by the choice of $u$. Since $|a|,|u|\le\beta/2$ and $\beta\le 2\sqrt{|\gamma|}$, every child angle is at most $2\sqrt{|\gamma|}$ in magnitude. [Pulse identity and balanced recursion](constructive.md#exact-synthesis-by-overlapping-pauli-strings)

For a Pauli string on a contiguous interval, split the bonds into two contiguous intervals whose bond counts differ by at most one. The two intervals share a single site. At that site choose the Pauli factors of $P,Q$ whose product is $i$ times the factor of $W$, and copy the other factors of $W$ to the corresponding intervals. Thus $PQ=iW$. Iterate (C.10) to realize $R_F(\delta)$ for $0<\delta\le\delta_N$, stopping at strings with at most one bond. At depth $\ell$ a surviving interval has at most $\lceil(N-1)/2^\ell\rceil$ bonds. There are at most $L$ elementary rotations, each on a single site or a nearest-neighbor bond. For $0\le\ell\le d$ the maximal angle at that depth is bounded by $4(\delta/4)^{1/2^\ell}$, since these bounds start at $\delta$ and satisfy the recursion $v_{\ell+1}=2\sqrt{v_\ell}$. They are all at most $\rho_N$, so each use of (C.10) is in range.

Apply the rightmost factor first in every product in (C.10). Place the resulting elementary rotations in that chronological order, one in each interval of length $\tau$, with idle intervals if needed. In an interval starting at $t_q$ use the interaction-picture Hamiltonian

$$
P(t)=\frac{\alpha_q}{\tau}g\left(\frac{t-t_q}{\tau}\right)P_q,
$$

where $P_q$ is the elementary Pauli string and $|\alpha_q|\le\rho_N$. The signed time integral is $\alpha_qP_q$, so the time-ordered propagator of these pulses is exactly $e^{-i\delta F}$. For $0\le t\le T$ define the physical drive by

$$
H(t)=H_0+Q(t),\qquad Q(t)=e^{-itH_0}P(t)e^{itH_0}.
\tag{C.11}
$$

The propagator $U(t)$ of (C.11) obeys $i\partial_t(e^{itH_0}U(t))=P(t)e^{itH_0}U(t)$, giving $U(T)=D e^{-i\delta F}$. The conjugation in (C.11) is a product of on-site rotations. It preserves support and norm. Take the decomposition of $Q$ by the support of each pulse and extend (C.11) periodically from $[0,T]$. Every pulse vanishes on neighborhoods of its interval boundaries, so the extension is smooth. At each time at most one pulse term is active and its strength is at most $G\rho_N/\tau\le J(1-\pi/x)e^{-(\log N)^2}$. Adding the on-site field meets the full budget $J$.

For a pulse on $X$ with $|X|\le2$, differentiation of the conjugation in (C.11) gives factors of the commutator with $H_{0,X}=(\pi J/x)\sum_{i\in X}Z_i$, whose operator-norm bound as a map is $2\|H_{0,X}\|\le4\pi J/x$. Differentiation of the rescaled bump gives factors of $\tau^{-1}$. At any time the same bound applies to the sum over terms containing a fixed site, since only one pulse has a nonzero derivative there. Thus for $r\ge0$,

$$
\sup_{t,i}\sum_{X\ni i}\frac{\|\partial_t^r Q_X(t)\|}{J^{r+1}}
\le \frac{1-\pi/x}{G}e^{-(\log N)^2}
\sum_{j=0}^r\binom rj\|g^{(j)}\|_\infty
\left(\frac{4\pi}{x}\right)^{r-j}
\left(\frac{NL}{x}\right)^j.
\tag{C.12}
$$

For fixed $r$, the sum grows at most as $N^{(1+\log_2 5)r}$, so (C.12) proves (C.1). The estimate is uniform also for $x\in(\pi,\pi+1]$.

## C.4. Resonance and observation time

All sites have the same static field coefficient $\pi J/x$. The construction uses the exact common resonance $TH_0=(\pi/N)\sum_i Z_i$, a size-dependent sequence of selected bonds, and the small signed pulse angles in (C.9). Each nonzero pulse term has an open interval of zero amplitude, so its temporal Fourier series has infinitely many harmonics. The derivative bounds therefore apply to smooth drives with an amplitude that shrinks with $N$, while a class restricted to a fixed Fourier bandwidth requires a separate argument.

At the specified splitting $\delta=\delta_N$, the operator-norm difference from the on-site propagator satisfies $\|U-D\|=2\sin(\delta_N/2)$ and $\|U^\ell-D^\ell\|\le 2\ell\sin(\delta_N/2)$ for integer $\ell\ge0$. On the polarized pair $U$ is exactly $-e^{-i\delta_N\sigma_x}$. With initial state $|0^N\rangle$, the $Z_1$ expectation equals $\cos(2\ell\delta_N)$ under $U^\ell$ and $1$ under $D^\ell$. The difference $2\sin^2(\ell\delta_N)$ first meets or exceeds any fixed contrast in $(0,2)$ in $\Theta(1/\delta_N)$ periods as $N$ grows. The nearest integer to $\pi/(2\delta_N)$ gives a difference at least $1+\cos\delta_N$. At fixed $x$, this is a time scale of $\exp[\Theta_x(N(\log N)^2)]$ periods.

To test the sensitivity of this signal to a common detuning, set $H_{0,\epsilon}=(\pi+\epsilon)(J/x)\sum_i Z_i$ and retune the physical pulses to $Q_\epsilon(t)=e^{-itH_{0,\epsilon}}P(t)e^{itH_{0,\epsilon}}$ on $[0,T]$. This keeps the interaction-picture pulse word fixed. The drive remains within budget for $|\epsilon|\le\min\{\pi,x-\pi\}/2$, since the static strength increases by at most half of the available margin and $e^{-(\log N)^2}<1/2$ for $N\ge4$. The polarized block becomes $-e^{-i\epsilon\sigma_z}e^{-i\delta_N\sigma_x}$. Its transition probability from $|0^N\rangle$ to $|1^N\rangle$ after any integer number of periods is bounded above by

$$
\frac{\sin^2\delta_N}{\sin^2\delta_N+\cos^2\delta_N\sin^2\epsilon}.
$$

The numerator is the squared transverse component of the block's Pauli coefficients, and the denominator is the squared length of their vector. Thus within the stated budget, a detuning $\delta_N\ll|\epsilon|\ll1$ suppresses the polarized-state signal. The estimate concerns the transition probability. Determining the cost of exact logarithms for the detuned propagator is a separate question.

Run `python -B scripts/verify_homogeneous.py` from the manuscript directory with NumPy installed. The finite checks use a moderate splitting to test the eigenspace and commutator identities, including logarithms that mix degenerate complementary blocks. A separate 110-digit calculation replays the pulse word at $\delta=\delta_N$ from (C.9) for small chains. Its error tolerance is relative to the splitting and includes the off-diagonal polarized entry of magnitude $\sin\delta_N$. These checks test finite examples of the formulas used in the proof. [Verification script](scripts/verify_homogeneous.py) · [Recorded output](results/homogeneous-check.txt)
