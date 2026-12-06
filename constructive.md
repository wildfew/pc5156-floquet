# An explicit pulse sequence for the Floquet logarithm obstruction

[Main manuscript](paper.md)

The main construction uses short-time Lie-algebra reachability to mix two polarized product states exactly. Here a global Pauli product supplies the mixing and admits an explicit nearest-neighbor synthesis. This variant gives a smooth drive with a polynomial number of pulse intervals and a specified nonzero splitting $\delta_N=\exp[-\Theta_x(N\log N)]$ at fixed $x=NJT>\pi$. It retains the lower bound for all Hermitian logarithm branches up to an explicit $O(N^{-1})$ correction in the dimensionless interaction norm.

## Statement

Let $N\ge2$, $J>0$, $x>\pi$, and $T=x/(NJ)$. Use the one-site angles from the main manuscript,

$$
\alpha=\min\{1,(x-\pi)/\pi\},\qquad
\varepsilon=2^{-N}\alpha,\qquad
b_i=\frac{\pi(1+\varepsilon 2^{i-1})}{N+\varepsilon(2^N-1)}.
$$

Set $A_0=\sum_i b_i Z_i$, $D=e^{-iA_0}$, and $F=X_1\cdots X_N$. Define

$$
\begin{aligned}
d&=\left\lceil\log_2(N-1)\right\rceil,&
g_N&=\frac{2\varepsilon}{N+1},\\
\rho&=\min\left\{\frac18,\frac{x-\pi}{16N5^d}\right\},&
\delta_N&=\min\left\{\frac{g_N}{8N},\,4\left(\frac{\rho}{4}\right)^{2^d}\right\}.
\end{aligned}
\tag{1}
$$

For every $0<\delta\le\delta_N$, there is a $C^\infty$ periodic nearest-neighbor qubit drive with per-site strength at most $J$ whose propagator is

$$
V_\delta=e^{-i\delta F}D.
$$

The drive uses one simultaneous on-site-field interval and at most $5^d$ single-term intervals. For every Hermitian $K$ with $e^{-iTK}=V_\delta$, and all $\kappa\ge0$,

$$
T\mathcal L_\kappa(K)
\ge e^\kappa\left(\pi-b_{\max}-\delta-2\pi N\frac{\delta^2}{g_N^2}\right)
\ge e^\kappa\left(\pi-b_{\max}-\frac{1}{4N}\right).
\tag{2}
$$

In particular, $b_{\max}<3\pi/(2N)$ gives an unweighted cost of at least $(\pi-O(N^{-1}))/T$. The constants in (1) apply to both parities of $N$.

## Exact synthesis by overlapping Pauli strings

The pulse identity is a small-angle specialization of the depth-five decomposition of Clinton, Bausch, and Cubitt. The application here uses a balanced overlap of contiguous supports and an explicit bound on the depth and pulse budget. [Clinton, Bausch, and Cubitt, Lemma 8 and Eq. (46)](https://arxiv.org/pdf/2003.06886#page=25)

For a Hermitian Pauli string $P$ write $R_P(t)=e^{-itP}$. Suppose two Pauli strings $P,Q$ anticommute and $PQ=iW$, with $W$ Hermitian. For $|\gamma|\le1/4$ define

$$
\beta=\arcsin\sqrt{|\sin\gamma|},\qquad
a=\tfrac12\operatorname{sgn}(\gamma)\beta,\qquad
u=-\tfrac12\arctan\!\big(\cos(2a)\tan\beta\big).
$$

Then

$$
R_W(\gamma)=R_Q(u)R_P(a)R_Q(\beta)R_P(-a)R_Q(u).
\tag{3}
$$

Indeed, $R_P(a)QR_P(-a)=\cos(2a)Q+\sin(2a)W$. On expanding the exponential of this involution, the outer $R_Q(u)$ factors leave $W$ invariant under multiplication from the two sides, since $QW=-WQ$. The remaining terms become

$$
R_Q(2u)\big(\cos\beta\,I-i\cos(2a)\sin\beta\,Q\big)
=\sqrt{1-\sin^2(2a)\sin^2\beta}\,I
$$

by the choice of $u$. The coefficient of $-iW$ is $\sin(2a)\sin\beta=\sin\gamma$, and the scalar coefficient is $\cos\gamma>0$. This proves (3), including $\gamma=0$. The parameters satisfy $|u|\le\beta/2$ and $|a|=\beta/2$. Since $\sqrt{|\sin\gamma|}\le\sqrt{|\gamma|}\le1/2$ and $\arcsin v\le 2v$ for $0\le v\le1/2$, all five angles have magnitudes at most $2\sqrt{|\gamma|}$.

Now let $W$ be a Pauli product with nonidentity factors on a contiguous interval of length $m\ge3$. Divide its $m-1$ bonds into two adjacent subintervals of $\lfloor(m-1)/2\rfloor$ and $\lceil(m-1)/2\rceil$ bonds, sharing one site. Assign the Pauli factors of $W$ away from the shared site to the respective strings $P,Q$. At the shared site choose an ordered pair of distinct Pauli factors whose product is $i$ times the Pauli factor of $W$. This gives $PQ=iW$ with anticommutation only at the shared site. Apply (3) and recursively repeat on each factor till every support has one or two sites. At depth $\ell$ the number of bonds in any surviving interval is at most $\lceil(m-1)/2^\ell\rceil$. For $W=F$ the depth is thus at most $d$ from (1), and the number of final pulses is at most $5^d$.

To control the angles, let $p_\ell=4(\delta/4)^{1/2^\ell}$ for $0\le\ell\le d$. This sequence starts at $\delta$ and satisfies $p_{\ell+1}=2\sqrt{p_\ell}$. The choice of $\delta_N$ ensures $p_d\le\rho\le1/8$. Hence every application of (3) is in its stated range and every final pulse angle is at most $\rho$. A one-site or nearest-neighbor two-site Pauli rotation with angle $t$ takes time $|t|/J$ at signed strength $J$. The total duration of these constant pulses is at most $5^d\rho/J$.

The first interval can be taken to have duration $t_0=(T+b_{\max}/J)/2$ and integrated Hamiltonian $A_0$. The bound $b_{\max}<(\pi+(x-\pi)/2)/N$ shows that

$$
J(T-t_0)=\frac{JT-b_{\max}}2>\frac{x-\pi}{4N},\qquad
5^d\rho\le\frac{x-\pi}{16N}.
$$

Use a compactly supported smooth waveform on $(0,t_0)$ with unit integral and height below $J/b_{\max}$, multiplying $A_0$. Replace each constant Pauli pulse with a signed smooth bump of the same area and height at most $J$, increasing its duration by a factor below two. Such a bump is obtained by rescaling any smooth shape on $(0,1)$ valued in $[0,1]$ with integral above $1/2$. The Pauli pulses use less than half the remaining time and produce $e^{-i\delta F}$ exactly in the corresponding product order. Set the drive to zero in the unused time and extend periodically. The pulse count, per-site bound, and one-period evolution are as claimed.

## A lower bound for every logarithm branch

Write $S$ for a set of flipped spins, $\bar S$ for its complement, and

$$
\theta_S=\pi-2\sum_{i\in S}b_i,\qquad
\theta_{\bar S}=-\theta_S.
$$

For proper nonempty $S$, the absolute value of $\sin\theta_S$ is bounded below by $g_N$. To see this, put $Q_0=2^N-1$ and $B_S=\sum_{i\in S}2^{i-1}$. Then

$$
\frac{\theta_S}{\pi}
=\frac{N-2|S|+\varepsilon(Q_0-2B_S)}{N+\varepsilon Q_0}.
$$

If $N-2|S|=0$, the odd integer $Q_0-2B_S$ gives a numerator with magnitude at least $\varepsilon$. Otherwise the magnitude is at least $1-\varepsilon Q_0\ge 2^{-N}\ge\varepsilon$. The denominator is less than $N+1$. The distance of $\theta_S$ from $\{\pi,-\pi\}$ is at least $2b_{\min}\ge 2\pi/(N+1)$. Consequently

$$
|\sin\theta_S|\ \ge\ \frac{2}{\pi}\min\{|\theta_S|,\pi-|\theta_S|\}
\ \ge\ \frac{2\varepsilon}{N+1}=g_N.
$$

In the ordered basis $|S\rangle,|\bar S\rangle$, the block of $V_\delta$ is $e^{-i\delta\sigma_x}e^{-i\theta_S\sigma_z}$. Its eigenangles are $\pm\psi$, where $\psi=\arccos(\cos\delta\cos\theta_S)$. Because the $\theta_S$ are distinct, their absolute values are distinct between different complementary pairs. The function $\arccos(\cos\delta\cos\theta)$ is strictly increasing for $0\le\theta\le\pi$ when $\delta<\pi/2$. Therefore every block has two distinct eigenvalues and the full spectrum is simple. In the polarized pair the cat eigenvectors and eigenangles $\pi\pm\delta$ modulo $2\pi$ are exactly as in the main construction.

For a proper block with $\theta=\theta_S$, define $\varphi=\operatorname{sgn}(\theta)\psi$. The normalized Pauli axis with signed angle $\varphi$ is

$$
Q_S=\frac{\operatorname{sgn}(\theta)}{\sin\psi}
\big(\sin\delta\cos\theta\,\sigma_x-\sin\delta\sin\theta\,\sigma_y+
\cos\delta\sin\theta\,\sigma_z\big).
$$

Thus $V_\delta$ in this block equals $e^{-i\varphi Q_S}$. The expectation of $Q_S$ in $|S\rangle$ is

$$
\frac{\cos\delta\,|\sin\theta|}{\sqrt{\sin^2\delta+\cos^2\delta\,\sin^2\theta}}
=\big(1+\tan^2\delta/\sin^2\theta\big)^{-1/2}.
$$

Let $\eta_S$ be the weight of $|S\rangle$ on the $Q_S=-1$ eigenspace. Using $1-(1+v)^{-1/2}\le v/2$ for $v\ge0$ and $\tan\delta\le2\delta$ for $0\le\delta\le1/4$, we obtain $\eta_S\le\delta^2/g_N^2$. The eigenangle shift satisfies $|\varphi-\theta|\le\delta$. Indeed the derivative of $\arccos(\cos s\cos\theta)$ with respect to $s$ has magnitude $\sin s\,|\cos\theta|/\sqrt{\sin^2s+\cos^2s\,\sin^2\theta}\le1$ for $0\le s\le\delta$.

Set $A=TK$ and first suppose $\mathcal L_0(A)\le\pi$. Any decomposition $A=cI+\sum_{X\ne\varnothing}A_X$ with unweighted per-site strength at most $B$ satisfies $\sum_{X\ne\varnothing}\|A_X\|\le NB$. Therefore the spectral diameter of $A$ is at most $2N\mathcal L_0(A)\le 2\pi N$, by taking the infimum. Since $A$ commutes with $V_\delta$ and the spectrum is simple, the two logarithm eigenvalues in the proper block can be written $\lambda_S=\varphi+2\pi n_S$ and $\lambda_{\bar S}=-\varphi+2\pi n_{\bar S}$ with integers $n_S,n_{\bar S}$. Their diagonal expectation in $|S\rangle$ obeys

$$
\begin{aligned}
\big|\langle S|A|S\rangle-(\theta_S+2\pi n_S)\big|
&\le |\varphi-\theta_S|+\eta_S|\lambda_S-\lambda_{\bar S}|\\
&\le E_\delta,\qquad E_\delta:=\delta+2\pi N\,\delta^2/g_N^2 .
\end{aligned}
\tag{4}
$$

The choice $\delta\le g_N/(8N)$, with $g_N\le1$, gives $E_\delta\le(1/8+\pi/32)/N<1/(4N)$. This controls the error uniformly over all branch choices with $\mathcal L_0(A)\le\pi$.

Write the logarithm eigenvalues on the polarized cats as $\pi\pm\delta+2\pi n_\pm$. If $n_+\ne n_-$, the polarized off-diagonal matrix element has magnitude at least $\pi-\delta$. Only full-support terms contribute to that element, so $\mathcal L_0(A)\ge\pi-\delta\ge\pi-b_{\max}-E_\delta$. If $n_+=n_-=n$, the two polarized diagonal expectations are exactly $\pi+2\pi n$. The associated diagonal lifts at the polarized endpoints are $n$ for $\theta_\varnothing=\pi$ and $n+1$ for $\theta_{\{1,\ldots,N\}}=-\pi$. Along a monotone spin-flip path, these assigned integers must increase by at least one on some edge that flips site $i$. The exact diagonal expectation then increases by at least $2\pi-2b_i-2E_\delta$, using (4) and zero error at the endpoints. Only terms containing $i$ contribute to the change in diagonal expectation, and each contributes at most twice its operator norm. Hence $\mathcal L_0(A)\ge\pi-b_{\max}-E_\delta$ in this case as well. For $\mathcal L_0(A)>\pi$, the same bound holds immediately. Finally, $\mathcal L_\kappa(A)\ge e^\kappa\mathcal L_0(A)$ because every nonempty support has weight at least $e^\kappa$. This proves (2).

## Pulse and observation scales

Fix $x>\pi$ and set $p=1+\log_2 5$. The depth satisfies $N-1\le 2^d\le 2(N-1)$ and $(N-1)^{\log_2 5}\le 5^d\le 5(N-1)^{\log_2 5}$. For sufficiently large $N$ the second argument of the minimum defining $\rho$ is smaller, giving $\rho=\Theta_x(N^{-p})$. Formula (1) therefore gives

$$
\log\frac1{\delta_N}
=\max\left\{
N\log 2+\log\frac{4N(N+1)}{\alpha},\,
2^d\log(4/\rho)-\log 4
\right\}.
$$

The first argument grows as $N\log 2+O_x(\log N)$. The second grows as $\Theta_x(N\log N)$ and eventually sets the scale, so the specified angle is $\delta_N=\exp[-\Theta_x(N\log N)]$. The pulse count is at most $1+5(N-1)^{\log_2 5}$. Each smoothed mixing pulse has duration at most $2\rho/J$, which is $O_x(N^{1-p})$ in units of the period $T$. The smooth replacement also allows durations much shorter than this upper bound.

The finite-precision replay checks the signed words at the parameters in (1). [Replay procedure and output](verification.md#reproduce-the-constructive-pulse-words)

For every integer $\ell\ge0$, the norm distance from the on-site model satisfies $\|V_\delta^\ell-D^\ell\|\le 2\ell\sin(\delta/2)$ by telescoping. On the polarized pair the evolution is exactly $(-1)^\ell e^{-i\ell\delta\sigma_x}$. Starting in $|0^N\rangle$, the $Z_1$ expectation changes from $1$ under $D^\ell$ to $\cos(2\ell\delta)$ under $V_\delta^\ell$. The difference $2\sin^2(\ell\delta)$ first meets or exceeds any fixed contrast in $(0,2)$ in $\Theta(1/\delta)$ periods as $\delta$ tends to zero. Taking $\delta=\delta_N$ makes this $\exp[\Theta_x(N\log N)]$ periods for this stroboscopic test. The all-branch bound already applies to the single-period propagator at this splitting.

## An explicit finite-volume stability radius

Set $r_*=(2/\pi)\min\{g_N^2,2\delta\}$. If a unitary $V'$ obeys

$$
\|V'-V_\delta\|\le\frac{r_*}{96\pi N^2\,2^N},
\tag{5}
$$

then $\Lambda_\kappa(V')\ge e^\kappa(\pi-b_{\max}-1/(2N))$ for every $\kappa\ge0$.

First, the minimum chord distance $\Delta$ between distinct eigenvalues of $V_\delta$ is at least $r_*$. Between distinct complementary blocks the folded angles $|\theta_S|$ have spacing at least $\pi g_N$. Indeed, for two different strings the difference of their subset sums has numerator proportional to the difference of their cardinalities plus $\varepsilon$ times the difference of their binary weights. Its magnitude in those units is at least $\varepsilon$, by the same integer gap used to bound $g_N$. Apply this to representatives with positive $\theta_S$. If two folded angles are separated by $L\ge\pi g_N$, their images under $\psi(\theta)=\arccos(\cos\delta\cos\theta)$ differ by at least $(1-\cos L)/2\ge L^2/\pi^2$. This uses $\psi'(\theta)\ge\sin\theta/2$ and the fact that over an interval of length $L$ in $[0,\pi]$, the integral of $\sin\theta$ is at least $1-\cos L$. For opposite signs of the eigenangle the circular separation is at least $2\min\{\psi_{\min},\pi-\psi_{\max}\}$. Here $\psi_{\min}\ge\pi g_N/2$, since $\psi(\theta)\ge\min\{\theta,\pi/2\}$, and $\psi_{\max}=\pi-\delta$. The angular gaps therefore give the chord bound $\Delta\ge(2/\pi)\min\{g_N^2,2\delta\}$.

Write $\xi=\|V'-V_\delta\|$ and label the spectral projections of $V_\delta$ by $P_j$. On a circle of radius $\Delta/3$ around its $j$th eigenvalue, the norm of the resolvent of $V_\delta$ is at most $3/\Delta$. A Neumann-series bound gives resolvents throughout the straight-line interpolation to $V'$ when $\xi<\Delta/6$. The Riesz projection $\widetilde P_j$ of $V'$ inside the circle then has rank one by continuity, and the resolvent identity gives $\|\widetilde P_j-P_j\|\le 6\xi/\Delta$. Each eigenvalue of $V'$ is within $\xi$ of the eigenvalue of $V_\delta$ in its circle, since the resolvent of a normal matrix excludes spectral displacement above $\xi$.

For a Hermitian logarithm $A=\sum_j a_j\widetilde P_j$ of $V'$ with $\mathcal L_0(A)\le\pi$, the spectral diameter argument gives a scalar $c$ such that $|a_j-c|\le\pi N$ for every $j$. Adjust each $a_j$ to an angle $\widehat a_j$ within $2\xi$ whose exponential $e^{-i\widehat a_j}$ is the paired eigenvalue of $V_\delta$, and take $B=\sum_j\widehat a_j P_j$. The displacement bound follows from the chord-to-angle inequality for unit-circle points. Since each set of projections sums to the identity, subtracting $cI$ from both operators gives

$$
(A-cI)-(B-cI)
=\sum_j(a_j-c)(\widetilde P_j-P_j)
+\sum_j(a_j-\widehat a_j)P_j .
$$

The first sum has norm at most $6\pi N\,2^N\xi/\Delta$ by the projection estimates. Since the $P_j$ are pairwise orthogonal, the second sum has norm $\max_j|a_j-\widehat a_j|\le 2\xi$. Hence

$$
\|A-B\|\le 2\xi+6\pi N\,2^N\xi/\Delta\le 1/(4N)
$$

by (5). Adding $B-A$ as a full-support term gives $\mathcal L_0(B)\le\mathcal L_0(A)+1/(4N)$, so (2) gives the claimed bound for $A$. A logarithm with $\mathcal L_0(A)>\pi$ already satisfies the bound. At $\delta=\delta_N$ and fixed $x>\pi$, eventually $2\delta_N<g_N^2$, so the sufficient radius in (5) is $\Theta(\delta_N/(N^2\,2^N))=\exp[-\Theta_x(N\log N)]$. This estimate guarantees the bound throughout the stated ball. The optimal radius for this lower bound may be larger.

