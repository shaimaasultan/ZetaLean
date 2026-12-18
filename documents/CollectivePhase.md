# Controlling distinct odd products with the mirror cell

Use [DyadicMirror](DyadicMirror.md) with $c=1/2+it$, $s=c+v$, $r=c-v$ and $0<v<1/2$. Keep the primitive normalization, angular scale $\lambda=v/2$, and the cutoff $K(x)=1/(1+x^2)$. Write $L_v(t)=\lim_{N\to\infty} S_N$. The following is an unconditional average estimate. Its proof uses a short odd Möbius sum in addition to the mirror identities.

## Result

Let $T$ be sufficiently large and $1/\log T\le\delta<1/2$. Outside at most

$$\boxed{O\big(T^{1-4\delta^2}(\log T)^7\big)}$$

integer unit intervals meeting $[T,2T]$, every height in the band and **every** $\delta\le v<1/2$ satisfy

$$|L_v(t)|\ge
\frac{|B|\,|1-2^{-r}|\,|\chi(r)|}
{4\,|O(2c)|\,|1-2^{-\bar s}|\,(\sum_{d\le M,\ d\ {\rm odd}}d^{-1/2-v})^2}>0,
\qquad M=\lfloor T^{2\delta}\rfloor.$$

Here $O(z)=(1-2^{-z})\zeta(z)$, $\zeta(z)=\chi(z)\zeta(1-z)$, and $|B|=2\sqrt2\sinh(v\log2)$. The implied constant is absolute. Conjugation gives the negative heights. For fixed $\delta$ the exceptional fraction tends to zero. The estimate can be vacuous when $\delta$ is small. This is a density estimate in the paper's variables, with no claim of a new general zero-density bound.

## 1. Pair the collective phases before estimating them

The primitive quotient and $1-r=\bar s$ give

$$L_v(t)=\frac{B}{O(2c)}O(s)O(r)
=\frac{B(1-2^{-r})\chi(r)}{O(2c)(1-2^{-\bar s})}|O(s)|^2.$$

This fixes the phase of the entire sum whenever it is nonzero. Positivity of a squared modulus alone permits zero. To obtain a lower bound put

$$U_M(z)=\sum_{d\le M,\ d\ {\rm odd}}\mu(d)d^{-z},\qquad
E(z)=U_M(z)O(z)-1.$$

At every point with $|E(s)|<1/2$ the triangle inequality gives the claimed lower bound. The remaining argument controls the intervals where this pointwise test could fail.

## 2. The cotangent cutoff approximates the odd factor

Write $\ell=\log T$ and take $1/2+\delta-1/\ell\le\sigma\le1+1/\ell$, $T-2\le u\le 2T+2$, $z=\sigma+iu$. Uniformly,

$$O(z)=\sum_{n\ {\rm odd}} n^{-z}K(n/T)+O(T^{1/2-\sigma}).$$

Indeed apply Mellin inversion with $H(w)=\pi/(2\sin(\pi w/2))$ on $\Re w=1$ and move the integral of $H(w)T^w O(z+w)$ to $\Re w=-\sigma-1/4$. The residues are $O(z)$ and $\tfrac12 T^{1-z}H(1-z)$, the latter exponentially small. The new line stays between the kernel poles at $-2$ and 0. The functional equation and Stirling give $|O(-1/4+iy)|\ll(1+|y|)^{3/4}$ by absolute convergence at $5/4$. This gives the error by exponential decay of $H$. Polynomial strip growth from the functional equation and partial summation justifies the shift.

Since $|U_M|\ll \ell M^{1/2-\delta}$ and $M\le T$, the pointwise error after multiplication is $\ll\ell T^{-2\delta^2}$. The remaining error series is $\sum_{n\ {\rm odd}}b_n n^{-z}$ with

$$b_n=\sum_{d\mid n,\ d\le M}\mu(d)K(n/(dT))-\mathbf1_{n=1}.$$

The divisor cancellation $\sum_{d\mid n}\mu(d)=\mathbf1_{n=1}$ and the two tails of $K$ give

$$|b_n|\le \tau(n)
\begin{cases}
(n/T)^2& n\le M,\\
1 & M<n\le TM,\\
(TM/n)^2& n>TM .
\end{cases}$$

In particular this series converges absolutely for each fixed $T$ in the indicated strip.

## 3. Control the cross terms with the Gaussian mirror

For any subset of $R\le n<2R$ and complex coefficients $a_n$,

$$\int_{T-2}^{2T+2}\left|\sum a_n e^{-iu\log n}\right|^2du
\ll (T+R)\sum|a_n|^2.$$

To prove this, majorize the interval indicator by a constant times the paper's cell $\Delta(1,e^{(u-3T/2)/T})=2\operatorname{sech}^2((u-3T/2)/T)$. Its unscaled Fourier transform is $2\pi y/\sinh(\pi y/2)$, continuously 4 at zero, from the beta integral. Thus the absolute cross-term matrix is bounded by

$$C T(1+T|\log(n/m)|)^{-2}
\le C T(1+T|n-m|/(2R))^{-2}.$$

Every row sums to $O(T+R)$ by integral comparison. Symmetry and $2|a_na_m|\le |a_n|^2+|a_m|^2$ give the estimate. This is where distinct odd products are controlled collectively.

## 4. Sum the blocks and cover whole intervals

Use $\sum_{n<2R}\tau(n)^2\ll R\log^3(2R)$, since $(e+1)^2\le {e+3\choose3}$ at each prime power and counting ordered quadruples costs at most three harmonic sums times $2R$. Split dyadic blocks at $M,TM$. The squared integral on each block is bounded by

$$C(T+R)R^{-2\delta+2/\ell}\log^3(2R)w_R^2,$$

where $w_R$ is $(2R/T)^2$, 1 or $(TM/R)^2$ in the three ranges. For $R\le TM$, $R^{2/\ell}\le e^4$. In the first range $T R^{-2\delta}(R/T)^4\le T M^{-2\delta}$. In the middle range use

$$T M^{-2\delta}\ll T^{1-4\delta^2},\qquad
(TM)^{1-2\delta}\le T^{1-4\delta^2}.$$

Blocks split at a boundary cost at most an absolute factor. Beyond $TM$, the squared bound decreases geometrically up to the logarithm, since $1-2\delta+2/\ell-4\le-3$. Adding the $L^2$ norms of the $O(\ell)$ initial blocks and the geometric tail, then including the pointwise approximation error, gives

$$\int_{T-2}^{2T+2}|E(\sigma+iu)|^2du\ll T^{1-4\delta^2}\ell^5.$$

In each exceptional unit interval choose a witness $s$ in the target band with $|E(s)|\ge1/2$. The disk of radius $1/\ell$ about it lies in the enlarged rectangle, where $E$ is holomorphic. The disk mean-value inequality forces an integral of $|E|^2$ at least $\pi/(4\ell^2)$ there. The disks have bounded overlap because there is only one per integer unit interval. Integrating the preceding bound over $\sigma$ proves the result.

## What is still missing

At a reflected zero one has $E(s)=-1$ for **every** $M$. The disk argument only limits how often such a large deviation can occur. It cannot rule out even one such interval. A pointwise bound $|E(s)|<1$ for some $M$ at every admissible $s$ would suffice. No such bound is established here.

[CollectivePhase.lean](../lean/CollectivePhase.lean) verifies the finite symmetric row estimate and the implication from a strict error bound to nonvanishing. The Mellin analysis, mean-square bounds and disk argument are written proofs.
