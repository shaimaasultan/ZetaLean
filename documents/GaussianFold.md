# The prime angles in the half-unit disk test

## Which angles occur together?

For an odd rational prime $p\equiv1\pmod4$, choose $\pi_p=a+ib$ of norm $p$. The eight Gaussian integers of that norm are the four unit multiples of $\pi_p$ and of $\bar\pi_p$. There are four for $p=2$ and none for $p\equiv3\pmod4$. The counts follow from unique factorization in the Gaussian integers and the two-squares theorem. The eight elements represent two associate classes.

For $n\ge1$ write $n^2+1=\prod_p p^{e_p}$. The two log and angle identities in the question hold, with a qualification on the signs. A common factor of $n+i$ and $n-i$ divides $2i$, so for each odd prime all $e_p$ copies occur on one side of the conjugate pair in $n+i$. For odd $n$, the factor 2 occurs exactly once and contributes $\theta_2=\pi/4$ modulo $\pi/2$. Thus

$$L_n=\tfrac12\sum_p e_p\log p=\tfrac12\log(n^2+1),\qquad
U_n=\prod_p e^{4i\epsilon_p e_p\theta_p}
=\frac{(n+i)^4}{(n^2+1)^2}.$$

The sign $\epsilon_p$ is fixed by divisibility of $n+i$. For example $7+i=(1+i)(2-i)^2$ gives $\arctan(1/7)=\pi/4-2\arctan(1/2)$. Averaging over independent signs would destroy that identity. The first angular harmonic sums to zero over four units. The fourth is unchanged by the units and retains the actual phase.

## Exact cotangent calculation

With $k_n(x)=2x/(x^2+n^2)$ and $B(x)=\sum_{n\ge1}(-1)^{n-1}k_n(x)=1/x-\pi/\sinh(\pi x)$ as in [GammaLock](GammaLock.md), write $A_n=\Re U_n$. Direct expansion gives

$$1-A_n=\frac{8n^2}{(n^2+1)^2}
=2[k_n(1)+k'_n(1)]\le\frac8{n^2}.$$

The summands and derivatives are uniformly $O(n^{-2})$ near 1. Hence the full signed angular defect can be evaluated without any zero input,

$$\sum_{n\ge1}(-1)^{n-1}(1-A_n)=2[B(1)+B'(1)]
=\frac{2\pi}{\sinh\pi}(\pi\coth\pi-1).$$

The radial correction is also small,

$$0\le L_n-\log n=\tfrac12\log(1+n^{-2})\le 1/(2n^2).$$

[GaussianFold.lean](../lean/GaussianFold.lean) checks the unit rotation, multiplicative fourth-power formula given a factorization, angular defect, scalar lattice identity and logarithmic bound. The series and analytic arguments below are written proofs.

## Testing the exact radius for the corrected transform

Use [the same corrected transform](ShiftTest.md). For $\Re w>1$ away from its poles,

$$F(w)=2^wH(w)(w-1)\prod_{q>2}(1-q^{-w})^{-1},\qquad
H(w)=\pi/\sin(\pi w/2).$$

Here $q$ runs over **all odd rational primes**. The dyadic correction removed the Euler factor at 2. When using the angular identities take $n=q$, so the Gaussian primes in $U_q$ divide $q^2+1$, not $q$. Dropping $q\equiv3\pmod4$ would change the transform.

Put $P(w)=\sum_{q>2} A_q e^{-wL_q}$. The function

$$C(w)=\sum_{q>2}(q^{-w}-A_qe^{-wL_q})$$

is holomorphic for $\Re w>-1$. On compact sets each term is $O(q^{-\Re w-2})$, by the preceding bounds and $|1-e^{-z}|\le |z|e^{|z|}$. This estimate holds for every fixed higher unit-invariant cosine harmonic $\Re U_q^k$ as well, since $1-\cos(kx)\le k^2(1-\cos x)$. Also

$$R(w)=\sum_{q>2}\sum_{j\ge2}q^{-jw}/j$$

is holomorphic for $\Re w>1/2$ by absolute local uniform convergence. Thus both $C'$ and $R'$ satisfy the required Taylor growth bound at every $1+it$ by Cauchy's estimate. Their respective upper bounds on the limsup of the $m$th roots of the coefficient magnitudes are $1/2$ and $2$.

On $1<\Re w<2$ take the logarithmic derivative,

$$\frac{F'}F=\log 2-\frac{\pi}{2}\cot\frac{\pi w}{2}+C'(w)+R'(w)+G(w),\qquad
G(w)=\frac1{w-1}-\sum_{q>2} A_q L_q e^{-wL_q}.$$

This identity continues $G$ meromorphically into $1/2<\Re w<2$, including a removable singularity at 1 because $F(1)=\pi$. At a zero of $F$ in this region $G$ has a pole of residue exactly its multiplicity. No other term can cancel it. Thus the extra prime angles have been included exactly, and their difference from the unmodified first prime sum is analytic well beyond the target disks.

## The remaining coefficient estimate

To keep all individual prime sums absolutely convergent at the expansion point, take $b=5/4+it$. The open disks of radius $3/4$ about these points cover $1/2<\Re w<2$. The original half-unit disks cover $1/2<\Re w<3/2$, and $F$ is already zero-free between the two right edges by the Euler product. The two all-height tests are therefore equivalent. The Taylor coefficients of $G(b+z)$ are explicitly

$$g_m(t)=(-1)^m\left[(b-1)^{-m-1}
-\frac1{m!}\sum_{q>2} A_q L_q^{m+1}e^{-bL_q}\right].$$

The exact target is $\limsup_{m\to\infty}|g_m(t)|^{1/m}\le4/3$ for every real $t$. Absolute convergence alone gives the bound 4 from the initial radius $1/4$. The pole subtraction must be kept together with the prime sum. Replacing the angular factors by 1 and $L_q$ by $\log q$ changes these coefficients by those of $C'$ up to sign, with root growth at most $4/9$ here. Thus this replacement cannot decide the target. In particular the angular cancellation of eight independent directions does not yield the needed cancellation in the actual prime moments. The exact half-unit radius remains open.
