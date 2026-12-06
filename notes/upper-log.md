# Verification log for the positive theorem

Physics Commons entry PC-005156 asks for a uniform support-size-weighted exact Hermitian Floquet logarithm. The companion proof gives a uniform estimate throughout $NJT\le\pi$. For an interacting scalar-stripped drive it uses the principal logarithm. Purely on-site drives use the sum of the one-site logarithms, which also handles a possible eigenvalue $-1$ at the endpoint. A scalar term contributes its unwrapped time average. [Catalogue entry](https://openrsi.foundation/openrsi-physics/#commons/p/PC-005156) · [Companion proof](../upper-bound.md)

## Endpoint argument

1. Set $q=\sum_{|X|\ge 2}b_X$ for $b_X=\int_0^T\|h_X(t)\|dt$. The incidence bound charges each multisite term at least twice. The on-site action is at most $x-2q$ and the full action is at most $x-q$, where $x=NJT$. The real unit-sphere estimate gives spectral clearance of at least $q$ from $-1$ when $q>0$. If $q=0$, on-site logarithms give the exact result directly even if the endpoint spectrum meets $-1$.
2. The formal logarithm in independent support variables eliminates every disconnected monomial. Words with the same monomial have the same intersection graph up to permutation, with repeated labels joined. Restricting to those variables makes distinct components commute at all times, so the logarithm splits. The $2^{m-1}$ majorant counts the successive block cuts. The tree count uses at most $m$ roots and at most $m^{m-1}$ assignments of a parent for each nonroot position. A leaf sum costs at most $kJT$. Rooting at the site gives a local cost $JT$. Rooting at a multisite label instead gives a global cost $q$ for the interaction part. Hermitian symmetrization preserves the exact coefficient sum.
3. Put $M=\lfloor cN\rfloor$ for $c=(16\pi k)^{-1}$. If $M=0$, putting the principal logarithm on all sites costs at most $\sqrt2 J/c$ in the weighted norm. Otherwise set $R=2\pi/x$. On $|z|\le R$, one-site logarithms are analytic by their norm-convergent series because $RJT\le 1/(8k)$. Their norm sum is at most $2R b_{\rm on}$. At $z=1$ the unitary angle bound improves this to $b_{\rm on}$. The first $M$ interaction coefficients have global norm sum at most $2Rq$ on the disk and $3q/2$ at $z=1$, so the approximate Hermitian logarithm has angular clearance at least $q/2$.
4. Duhamel comparison with the on-site dynamics bounds the exact and approximate propagator difference on $|z|=R$ by $D Rq$ for $D=e^{2\pi}+2e^{4\pi}$. The agreement through degree $M$ gives a zero of order at least $M+1$. Applying the scalar maximum-modulus principle to unit-vector matrix elements after dividing by $z^{M+1}$ gives an endpoint propagator error of $DqR^{-M}$.
5. The resolvent identity converts propagator error to principal-logarithm error. The product of resolvent bounds integrates to at most $\pi/\sin(q/2)\le\pi^2/q$, since its denominator is $(s-\cos(q/2))^2+\sin^2(q/2)$. The factor $q$ cancels. The bound remains uniform as $q$ tends to zero. In dividing the support-$N$ correction by $T$, retaining the first inverse power of $R$ gives $1/(RT)=NJ/(2\pi)$. The remaining $R^{-(M-1)}$ offsets the support weight for $\kappa=c\log(2)/2$, including arbitrarily small $T$ and $M=1$.

The earlier fixed-margin proof used a Cauchy tail estimate for the full complex-parameter principal logarithm. The endpoint argument instead applies complex analyticity to the difference of propagators and uses a logarithm estimate only for the two real-parameter unitaries. This also supplies constants that depend on $k$ alone.

## Reproduce the finite matrix checks

Run the script from the manuscript directory. It uses NumPy and SciPy. The saved run used Python 3.10.9, NumPy 1.23.1, and SciPy 1.11.2. [Script](../scripts/verify_upper.py) · [Saved output](../results/upper-check.txt)

~~~sh
python scripts/verify_upper.py
~~~

### Finite-dimensional coefficient check

Ran an in-memory Python check with NumPy 1.23.1 and SciPy 1.11.2 using random seed 5156. The test drive had three qubits, segment lengths $0.23$ and $0.17$, and terms on $\{0\}$, $\{1,2\}$, $\{1\}$, and $\{0,1\}$. On each segment the independent Hermitian support terms came from symmetrized complex standard-normal matrices, rescaled to operator norm $1/4$.

- Expanded the product of the two segment exponentials as a polynomial in four support variables through total degree four, then applied the ordinary logarithm series. All 16 disconnected monomials had combined operator norm at most $1.34\times 10^{-18}$.
- Checked Hermiticity of $i$ times all logarithm coefficients and the order-by-order local norm bound at $\kappa=0.2$. At common scaling parameter $z=0.01$, the operator-norm residual between the truncated series and SciPy's principal matrix logarithm was $1.73\times10^{-15}$.

### Endpoint check

Ran an in-memory Python check of a drive in which qubits $1,2$ have on-site terms $(1-\beta)Z_1$ and $(1-\beta)Z_2$. Their interaction changes from $\beta X_1X_2$ to $\beta Z_1X_2$ halfway through the period. Each of the other $N-2$ sites has a constant on-site $Z$ term. Then $J=1$, $T=x/N$, and $q=\beta T$. The product spectrum reduces to four active-pair eigenangles shifted by the on-site magnetization phases. The two segment matrices and their coefficient expansion therefore suffice for a numerical test without building the full Hilbert space.

- Evaluated all eight settings of $N\in\{104,208\}$, $x\in\{\pi,10^{-3}\}$, and $\beta\in\{1/4,2^{-10}\}$, corresponding to truncation orders $M=1,2$. The exact and approximate angular clearances satisfied the proven bounds. The smallest observed clearance divided by $q$ was $1.937959$ across both matrices and all settings.
- Checked the complex propagator error on eight equally spaced points of $|z|=R$, and verified the real-parameter propagator and logarithm residual bounds. The largest observed propagator error divided by $qR^{-M}$ was $0.933541$. The largest observed logarithm error divided by $R^{-M}$ was $0.000209873$.
- With $\beta=0$ and $x=\pi$, verified the eigenvalue $-1$ on the all-up state. The alternative on-site branch gives the exact generator in this case.

## Opened references

- Casas, *Sufficient conditions for the convergence of the Magnus expansion*. Theorem 3.1 and Lemma 3.2 give the parameter and sphere arguments underlying the classical operator-norm convergence bound. [Full text](https://arxiv.org/pdf/0711.2381)
- Moan and Niesen, *Convergence of the Magnus series*. This research paper was opened during the fixed-margin proof pass. [Full text](https://arxiv.org/pdf/math/0609198)
- Kuwahara, Mori, and Saito, *Floquet-Magnus Theory and Generic Transient Dynamics in Periodically Driven Many-Body Quantum Systems*. Lemma 1 and Appendix C give the few-body Floquet coefficient comparison. [Full text](https://arxiv.org/pdf/1508.05797)
