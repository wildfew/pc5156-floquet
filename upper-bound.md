# Uniform exact logarithms for $NJT\le\pi$

[Main manuscript](paper.md)

Let $\Lambda$ be a set of $N\ge 1$ sites with finite-dimensional Hilbert spaces. Write $H(t)=h_\varnothing(t)I+H_*(t)$, where each $h_X(t)$ is supported on $X$ and

$$
H_*(t)=\sum_{1\le |X|\le k}h_X(t),\qquad
\operatorname*{ess\,sup}_{t\in[0,T]}\max_{i\in\Lambda}
\sum_{X\ni i}\|h_X(t)\|\le J.
$$

The drive is Hermitian, $T>0$, and the scalar term is real and integrable. We use Hermitian support terms, which can be obtained by taking the Hermitian parts of the given terms while preserving the drive and the local bound. The support-size norm $\mathcal L_\kappa(K)$ is the infimum, over supported Hermitian decompositions $K=\sum_Y K_Y$, of $\max_i\sum_{Y\ni i}e^{\kappa |Y|}\|K_Y\|$. A scalar term on the empty set contributes zero. The frequency is $\omega=1/T$, so $NJT\le\pi$ corresponds to angular frequency $\Omega=2\pi/T\ge2NJ$.

**Theorem.** For every fixed integer $k\ge 1$, there are $\kappa>0$ and $C<\infty$ depending only on $k$ such that whenever $x=NJT\le\pi$, the one-period propagator $U(T)$ admits an exact Hermitian logarithm $K$ with

$$
e^{-iTK}=U(T),\qquad \mathcal L_\kappa(K)\le CJ.
$$

Write $U_*(T)$ for the propagator of $H_*$ and set

$$
q=\sum_{|X|\ge 2}\int_0^T\|h_X(t)\|\,dt.
$$

When $q>0$, take $K_*=(i/T)\operatorname{Log}U_*(T)$, with the principal matrix logarithm. When $q=0$, take the sum of one-site Hermitian logarithms divided by $T$, using eigenangles of magnitude at most $\pi$ on each site. This gives the same $K_*=(i/T)\operatorname{Log}U_*(T)$ whenever $-1$ is absent from the spectrum of $U_*(T)$. In both cases, reinstate the scalar phase by taking $K=K_*+(I/T)\int_0^T h_\varnothing(t)\,dt$. The bounds are independent of $N$, $T$, the site dimensions, and the available sets $X$.

The estimate uses the factor $q$ in a high-order propagator error to offset the sensitivity of the principal logarithm at angular distance of order $q$ from $-1$. Each interaction on two or more sites is counted at least twice in the incidence bound. That gives the angular clearance needed for both the exact propagator and the approximant.

## Scalar conventions

The theorem uses matched conventions for the drive and its logarithm. An arbitrary empty-support term in the drive contributes only a scalar phase, which the logarithm realizes exactly using an empty-support term at zero cost. Under the alternative convention $h_\varnothing\equiv0$, the same theorem and constants hold with the logarithm's decomposition restricted to nonempty supports. The proof represents $K_*$ by on-site terms, interaction coefficients on nonempty support unions, and, if needed, one full-support correction. Requiring $h_\varnothing\equiv0$ specifies the supplied decomposition. Terms on nonempty supports may have nonzero traces, and the constructed $K_*$ may have nonzero trace. The obstruction in the main manuscript uses a drive with $h_\varnothing\equiv0$. Its witnesses ignore scalar shifts, so the lower bound applies under either matched convention. [Obstruction proof](paper.md)

An asymmetric convention can fail at any fixed $N\ge1$. If an arbitrary $h_\varnothing$ is allowed in the drive and every term of the logarithm must have nonempty support, take $H(t)=(\pi/T)I$. Its per-site drive cost is zero, and $U(T)=-I$. Every Hermitian $K$ with $e^{-iTK}=-I$ has $\|K\|\ge\pi/T$. For each nonempty-support decomposition, the triangle inequality gives

$$
\|K\|\le\sum_{Y\ne\varnothing}\|K_Y\|
\le\sum_i\sum_{Y\ni i}\|K_Y\|
\le N\max_i\sum_{Y\ni i}\|K_Y\|.
$$

The infimum over these decompositions is therefore at least $\pi/(NT)$ at $\kappa=0$, and the lower bound also holds for $\kappa\ge0$. With $J>0$ and $N$ fixed, this diverges as $T\downarrow0$ even though $NJT\le\pi$.

## Action bounds and the choice of branch

Put $b_X=\int_0^T\|h_X(t)\|\,dt$, $b_{\rm on}=\sum_{|X|=1}b_X$, and let $H_{\rm on}(t)=\sum_{|X|=1}h_X(t)$. The integrated incidence bound yields

$$
\sum_{X\ni i}b_X\le JT,\qquad
b_{\rm on}+2q\le \sum_X |X| b_X\le x.
\tag{1}
$$

In particular, $\int_0^T\|H_*(t)\|\,dt\le b_{\rm on}+q\le x-q$ and $q\le x/2$.

For a Hermitian generator $F(t)$, every eigenvalue $\lambda$ of its propagator has an eigenangle of magnitude at most $\int_0^T\|F(t)\|\,dt$. For a unit eigenvector $v$, follow its unit Schrödinger trajectory $w(t)$, with $w(0)=v$ and $w(T)=\lambda v$. Regard the complex space as a real Hilbert space. Then $g(t)=\operatorname{Re}\langle v,w(t)\rangle$ satisfies $|g'|\le\sqrt{1-g^2}\,\|w'\|$, by orthogonality of $w$ and $w'$ in the real inner product. Integrating the derivative bound for $\arccos((1-\epsilon)g)$ and letting $\epsilon\downarrow0$ shows that $\arccos(\operatorname{Re}\lambda)\le\int_0^T\|w'\|\,dt\le\int_0^T\|F(t)\|\,dt$. The left side is the smallest magnitude of an eigenangle for $\lambda$. This is the real unitary case of the sphere argument for the Magnus analyticity radius. [Casas, Lemma 3.2](https://arxiv.org/pdf/0711.2381)

If $q>0$, (1) and the angle bound put all eigenangles of $U_*(T)$ inside $[-\pi+q,\pi-q]$. Its principal logarithm is therefore defined and has norm at most $x-q$. If $q=0$, the drive consists of independent on-site terms. Choose a Hermitian matrix $a_i$ with $e^{-ia_i}=U_i(T)$ for the one-site propagator, selecting eigenangles of the smallest magnitude. It satisfies $\|a_i\|\le b_{\{i\}}\le JT$. The factors commute, so $A=\sum_i a_i$ gives $e^{-iA}=U_*(T)$ and $\mathcal L_\kappa(A/T)\le e^\kappa J$. Its norm is at most $x\le\pi$. Hence $A=i\operatorname{Log}U_*(T)$ whenever $-1$ is absent, and the stated on-site branch also handles a possible eigenvalue $-1$. This proves the theorem for $q=0$, including $x=0$. For $k=0$ the drive is scalar and the conclusion is immediate.

## Connected coefficients involving interactions

Let $U(z)$ be the time-$T$ propagator with generator $-izH_*(t)$ for complex $z$. Its Dyson series is entire, since the order-$m$ term is bounded by $(|z|x)^m/m!$. Near $z=0$, the ordinary logarithm series in $U(z)-I$ defines the Taylor series of $i\log U(z)$. Denote its order-$m$ coefficient by $A_m^{\rm tot}$. We split this coefficient according to whether an interaction label of size at least two occurs.

Introduce commuting indeterminates $u_X$ multiplying the corresponding $-ih_X(t)$. The Dyson series $I+D$ and the formal series $\log(I+D)$ give a power series in these variables. A degree-$m$ word $(X_1,\dots,X_m)$ contributes to $\prod_j u_{X_j}$. Its coefficient is a sum over cuts of the word into $p$ successive nonempty blocks, with the factor $(-1)^{p-1}/p$ multiplying the product of the blockwise Dyson integrals. Each block integral has norm at most the product of its $b_X$ values, by extending its ordered time simplex to a cube after taking norms. The norm of the total word contribution is at most $2^{m-1}\prod_j b_{X_j}$. It acts on the union of the supports in the word.

Join positions of a word when their supports intersect. The coefficient of any monomial with disconnected intersection graph vanishes after collecting all its words. Indeed, restricting the drive to the variables occurring in that monomial gives disjoint site unions for the different components. Repetitions of a label belong to a single component. The components commute at all times, so their propagators factor by differentiation and uniqueness. The formal logarithm is the sum of their logarithms by the series identities for commuting factors. Hence it has no monomial that uses variables in different components.

Set all $u_X=z$. For each $m$, write $A_m$ for the contribution to $A_m^{\rm tot}$ from words containing at least one label of size at least two. Equivalently, $A_m$ is the order-$m$ coefficient of the difference between $i\log U(z)$ and the analogous function for $H_{\rm on}$. The logarithms are skew-Hermitian for real $z$ near zero, so $A_m$ is Hermitian. Group surviving words by their support union $Y$, with $|Y|\le km$, and take the Hermitian part of each grouped contribution. This preserves the sum $A_m=\sum_Y A_{m,Y}$ and can only decrease the grouped norms.

For the local estimate at a site $i$, choose a root position with support containing $i$ and a spanning tree in the intersection graph. There are at most $m$ root choices and at most $m^{m-1}$ compatible labeled trees per root, since a tree is specified by the parent of each nonroot vertex. Sum $\prod_j b_{X_j}$ over tuples with each tree edge realized by an intersection. Summing out a leaf with parent support $X$ costs at most $\sum_{Y\cap X\ne\varnothing}b_Y\le kJT$. The final root costs at most $JT$. For a global estimate, choose a root whose support has size at least two, which is available in each of the retained words. The leaf costs are unchanged, and the final root sum now costs $q$. Multiplying these tree bounds by the word coefficient bound gives

$$
\begin{aligned}
\max_i \sum_{Y\ni i}e^{\kappa |Y|}\|A_{m,Y}\|
&\le e^{\kappa k}(JT)\,m\big(2 e^{\kappa k}k m JT\big)^{m-1},\\
\|A_m\|&\le q\,m\big(2 k m JT\big)^{m-1}.
\end{aligned}
\tag{2}
$$

For $m=1$ the last factor in each line equals one. This argument uses only a finite-order expansion. For a nested-commutator treatment of few-body Floquet coefficients, see [Kuwahara, Mori, and Saito, Lemma 1 and Appendix C](https://arxiv.org/pdf/1508.05797).

## Approximation on a complex disk

Choose

$$
c=(16\pi k)^{-1},\qquad \kappa=c\log(2)/2,\qquad M=\lfloor cN\rfloor.
\tag{3}
$$

We continue with $q>0$. If $M=0$, the principal logarithm has norm at most $x$ by the angle estimate. Use $K_*$ as one operator supported on all sites. Its cost is at most $e^{\kappa N}NJ\le (\sqrt{2}/c)J$. For the remaining case $M\ge1$, we have $N\ge 1/c$. Set $R=2\pi/x\ge2$, so that $RJT=2\pi/N\le 1/(8k)$.

Let $V_i(z)$ be the one-site time-$T$ propagator with generator $-iz h_{\{i\}}(t)$, and set $a_i(z)=i\log V_i(z)$ using the series at the identity. For $|z|\le R$ it converges because

$$
\|V_i(z)-I\|\le e^{|z|b_{\{i\}}}-1,\qquad |z|b_{\{i\}}\le 1/8.
$$

It is analytic on an open neighborhood of this disk and $\|a_i(z)\|\le 2|z|b_{\{i\}}$. Indeed, for $0\le t\le 1/8$ the majorant $-\log(2-e^t)$ is at most $2t$, as follows from its derivative $e^t/(2-e^t)\le 2$. Define $A_{\rm on}(z)=\sum_i a_i(z)$ and $V(z)=e^{-iA_{\rm on}(z)}$, the exact time-$T$ propagator of $-iz H_{\rm on}$. The real angle estimate gives the sharper bound $\|A_{\rm on}(1)\|\le b_{\rm on}$.

Set $P_M(z)=\sum_{m=1}^M z^m A_m$ and $B(z)=A_{\rm on}(z)+P_M(z)$. For $m\le M$ and $|z|\le R$,

$$
2k m |z| JT\le 2k c N R JT=4\pi k c=1/4.
$$

The second line of (2) gives $\|P_M(z)\|\le 2|z|q$, using $\sum_{m\ge1}m(1/4)^{m-1}=16/9<2$. At $z=1$ the ratio is at most $2 k c x\le1/8$, so the same calculation gives $\|P_M(1)\|\le (64/49)q\le 3q/2$. The Hermitian matrix $B(1)$ has norm bounded by

$$
\|B(1)\|\le b_{\rm on}+3q/2\le x-q/2\le\pi-q/2.
\tag{4}
$$

On the circle $|z|=R$, Duhamel's identity for the difference of propagators gives

$$
\|U(z)-V(z)\|\le |z|q\,e^{|z|(b_{\rm on}+q)}\le e^{2\pi}R q.
$$

To see the first inequality, differentiate the product of full evolution from time $s$ to $T$ and on-site evolution from $0$ to $s$. The insertion is bounded by $|z|\|H_*(s)-H_{\rm on}(s)\|$. The product of the two evolution norms is bounded by $e^{|z|(b_{\rm on}+q)}$ using their integrated generator norms. For the approximant, the matrix exponential difference formula gives

$$
\|e^{-iB(z)}-V(z)\|
\le \|P_M(z)\|e^{\|A_{\rm on}(z)\|+\|P_M(z)\|}
\le 2e^{4\pi}R q .
$$

For the exponential formula, differentiate $e^{-i(1-s)B(z)}e^{-isA_{\rm on}(z)}$ on $0\le s\le1$ and integrate. The bound on the exponent uses $\|A_{\rm on}(z)\|+\|P_M(z)\|\le 2R(b_{\rm on}+q)\le4\pi$.

By construction $B(z)$ agrees with $i\log U(z)$ through degree $M$ at zero, so $U(z)-e^{-iB(z)}$ vanishes to order at least $M+1$. Apply the maximum-modulus principle to $z^{-M-1}(U(z)-e^{-iB(z)})$ by taking scalar matrix elements between unit vectors. This gives

$$
\|U(1)-e^{-iB(1)}\|\le D q R^{-M},\qquad D=e^{2\pi}+2e^{4\pi}.
\tag{5}
$$

## Exact logarithm and uniform constants

For unitaries $U,V$ with eigenangles of magnitude at most $\pi-\delta$, where $0<\delta\le\pi/2$, the principal logarithm satisfies

$$
\begin{aligned}
\|\operatorname{Log}U-\operatorname{Log}V\|
&\le \|U-V\|\int_0^\infty\frac{ds}{(1-s)^2+4s\sin^2(\delta/2)}\\
&\le \frac{\pi}{\sin\delta}\|U-V\|.
\end{aligned}
\tag{6}
$$

In fact the principal logarithm of each unitary $W$ has the representation

$$
\operatorname{Log}W=\int_0^\infty \left[\frac{I}{1+s}-(W+sI)^{-1}\right]ds .
$$

It follows by diagonalizing $W$ and using the scalar integral for the principal logarithm. The scalar identity follows by integration on the positive real axis and analytic continuation to the slit plane. Apply the resolvent identity to the difference. From the spectral theorem, the norm of each inverse is at most $[(1-s)^2+4s\sin^2(\delta/2)]^{-1/2}$. The product of the inverse norm bounds is the integrand in (6). Its denominator equals $(s-\cos\delta)^2+\sin^2\delta$, so we can bound the integral by its value over the real line, $\pi/\sin\delta$.

Apply (6) with $U=U(1)=U_*(T)$, $V=e^{-iB(1)}$, and $\delta=q/2$. Both angular bounds follow from (1) and (4). Since $0<q\le\pi/2$ we have $\sin(q/2)\ge q/\pi$. Also $i\operatorname{Log}V=B(1)$. With (5) this gives

$$
\|i\operatorname{Log}U_*(T)-B(1)\|\le \pi^2 D R^{-M}.
\tag{7}
$$

Use $(i\operatorname{Log}U_*(T)-B(1))/T$ as one Hermitian operator on the full set $\Lambda$. The choice $R=2\pi/(NJT)$ retains the first inverse power of $R$ when $T$ is small. Specifically,

$$
\begin{aligned}
e^{\kappa N}\frac{\pi^2 D R^{-M}}{T}
&=\frac{\pi D}{2}\,J N e^{\kappa N} R^{-(M-1)}\\
&\le 2\pi D JN e^{-\kappa N}\\
&\le \frac{4\pi D}{e c\log 2}\,J.
\end{aligned}
\tag{8}
$$

Here $R\ge2$, $M\ge cN-1$, and $\sup_{v\ge0} v e^{-\kappa v}=1/(e\kappa)$. To decompose $B(1)/T$, the on-site logarithms cost at most $e^\kappa J$. For the remaining terms apply the first line of (2). Since $\kappa k\le1$ and $mJT\le c x\le c\pi$, the ratio $2e^{\kappa k}k m JT$ is at most $e/8<1/2$. After division by $T$, summing the costs for $1\le m\le M$ gives at most $4eJ$. Thus an explicit bound valid also in the small-$N$ and on-site cases is

$$
C=5e+\frac{\sqrt2}{c}+\frac{4\pi D}{e c\log 2}.
$$

Numerically, $D=574{,}038.1179\ldots$ and the coefficient of $k$ in $C$ is $16\sqrt2\,\pi+64\pi^2D/(e\log 2)=192{,}442{,}357.57\ldots$. The constant $C$ is a sufficient estimate for existence. The threshold theorem makes an optimality claim about the frequency, with $C$ allowed to depend on $k$.

Combining the on-site logarithms, finite-order interaction coefficients and full-support correction gives $T K_*=i\operatorname{Log}U_*(T)$ exactly for $q>0$. Finally, $U(T)=e^{-i\int_0^T h_\varnothing(t)\,dt}U_*(T)$ by scalar commutativity. Reinstating its time-average scalar on the empty support gives the claimed $K$ with the same cost.
