# Centered oscillations and the zeta remainder

The equal-weight standing wave gives **unconditional cancellation of the odd projection** of the actual left contour. The single centered traveling wave fails at the first pair. The distinction matters for the RH claim.

## 1. Fix the same grid and spectral weight

Keep [the even cotangent profile](EvenWeight.md), $a=r=1/8$, $b=\pi/2$, $c=-1/6$, $x_n=1/2+4n$. Write $u=x-1/2$, $z=s-1/2$ and

$$W(s)=-\tfrac12\exp(1-\cos(bz)),\qquad P(s)=L(s)W(s),\qquad L=\xi'/\xi.$$

We change the paper's factor $e^{isx}$. On the critical line, $T(s,u)=e^{zu}$ gives $e^{itu}$, whereas $e^{izu}$ would give $e^{-tu}$. For real $u$,

$$|T(s,u)|=|T(s,-u)|\quad\Longleftrightarrow\quad u=0\ \text{or}\ \Re s=1/2.$$

Assuming the latter equality of magnitudes for every zero at one nonzero node would assume RH. To preserve magnitude under reflection throughout the strip, use the equal-weight combination

$$K(s,u)=\frac{T(s,u)+T(s,-u)}2=\cosh(zu).$$

This gives $\cos(tu)$ on the critical line. It is entire in $s$ and invariant under either $s\mapsto1-s$ or $u\mapsto-u$. Its two constituent exponentials may still have unequal magnitudes off the line.

## 2. Actual contour and residue identity

For $V=K,T$ use upward contours

$$
A_V(u)=\frac1{2\pi i}\int_{(1-c)}P(s)V(s,u)\,ds,\qquad
R_V(u)=\frac1{2\pi i}\int_{(c)}P(s)V(s,u)\,ds .
$$

Between the lines, $|V(s,u)|\le e^{2|u|/3}$ and $|W(s)|\le\tfrac12\exp(1-\tfrac12\cosh(b\Im s))$. By the outer-line logarithmic bounds in [K2](K1_K2.md) the integrals converge absolutely. Along the [good horizontal edges](../lean/ZetaLogDeriv.lean#L683), $L=O(\log^2 |t|)$ by the zeta bound and Stirling's formula, so the horizontal integrals vanish in the limit. The [unit-height zero count](../lean/ZetaZeros.lean#L266) gives absolute convergence of the residues. Only zeros of xi contribute, so

$$A_V(u)-R_V(u)=Z_V(u)=\sum_{\rho\ {\rm distinct}}m_\rho W(\rho)V(\rho,u).$$

For the standing wave, the left integrands agree pointwise at opposite offsets. Thus

$$\boxed{\frac{R_K(4n)-R_K(-4n)}2=0\quad(n\in\mathbb Z).}$$

There is also a zeta-specific identity. The functional equation gives $P(1-s)=-P(s)$. Reflection exchanges the two contours, and $K(1-s,u)=K(s,u)$, whence $A_K(u)=-R_K(u)$. Consequently

$$\boxed{R_K(u)=-Z_K(u)/2,\qquad A_K(u)=Z_K(u)/2.}$$

For the traveling wave instead, $A_T(u)=-R_T(-u)$. By linearity $R_K(u)=(R_T(u)+R_T(-u))/2$. Using the standing wave in the integral takes exactly the even projection of the traveling-wave output.

**Scope.** This cancels the odd part for every real offset. It does not prove $R_K=0$. Even a hypothetical $\rho=1/2+d+i\gamma$ with $d\ne0$ contributes a multiple of

$$\cosh(du)\cos(\gamma u)+i\sinh(du)\sin(\gamma u).$$

Both terms are even in $u$. Thus an off-line zero would satisfy the same symmetry individually. The proposed reverse implication to RH does not follow. Nor has the synthesized output been identified with the spatial calibration $W(x_n)=-1/2$.

## 3. Centering alone fails at the first pair

For the same weight we prove

$$R_T(4)>S/125>0,\qquad R_T(-4)<-S/125<0,$$

where $S=\sum_{\Im\rho>0}|\rho-1/2|^{-2}>0$ with multiplicity, as in [FirstPair §2](FirstPair.md). The integrals are real by conjugation and reversal of the line parameter. This calculation uses a rational certificate independent of the standing-wave proof.

Shift only the portion $|\Im s|\le4$ to the central line. The theta estimate in FirstPair excludes poles there. Write $L(1/2+it)=i\ell(t)$ and $w(t)=-W(1/2+it)=\tfrac12\exp(1-\cosh(bt))$. Pairing opposite $t$ gives

$$R_T(\pm4)=\pm\frac1\pi\int_0^4\ell(t)w(t)\sin(4t)\,dt+E_\pm.$$

On the joins and tails $|T(s,\pm4)|\le e^{8/3}$ is below the envelope $e^{4.5|\Im s|}$ used in [EvenWeight.md](EvenWeight.md). Thus $|E_\pm|<S/10^8$.

Set $D(t)=\ell(t)/(2tS)$ for $0<t\le4$. The paired Hadamard expansion in FirstPair makes $D$ a weighted average of $\Re[-|\lambda|^2/(\lambda^2+t^2)]$ for $\lambda=\rho-1/2$, $\Im\lambda>5$, $|\Re\lambda|\le1/2$. At zero each expression equals $1-2(\Re\lambda)^2/|\lambda|^2\in[49/50,1]$. Its variation from zero is at most $t^2/(25-t^2)$ by subtraction. The same bounds hold for $D$, including the limiting value at zero.

The [rational certificate](../script/check_centered_wave.py) proves

$$\int_0^2 tD(t)w(t)\sin(4t)\,dt>1/50.$$

Run **python script/check_centered_wave.py**. It divides $[0,2]$ into 256 equal intervals. It bounds $w$ by monotonicity, $3.14<\pi<3.15$ and positive Taylor series for cosh and exp with geometric remainder bounds. The sine lower bound uses a degree-39 Taylor polynomial about zero evaluated at the midpoint argument $4t_m$, with error at most $|4t_m|^{40}/40!+4|t-t_m|$. Where the sine lower bound is negative the script uses the upper bound for the nonnegative coefficient. All arithmetic and outward rounding use exact fractions.

On $[2,4]$, $|D|<3$ and $w<1/16000$ since $\cosh\pi>10$ and $e^3>20$. The absolute contribution there is below $9/8000$. Multiplying the normalized lower bound by $2S/\pi>S/2$ and subtracting the tail error proves the claims since $(1/50-9/8000)/2-10^{-8}>1/125$.

As a numerical cross-check, sampling at $s=c+4ik/N$, $-N\le k\le N$, with weights $4/(2\pi N)$ for $N=128,256$ gave $R_T(4)\approx+0.0005767560237922064$ and $R_T(-4)\approx-0.0005767560237922064$. The displayed precision cannot decide whether their sum vanishes.

## Verification

[CenteredWave.lean](../lean/CenteredWave.lean) checks the wave identities, traveling magnitude criterion, standing-wave lattice identity for the contour integral, exchange of opposite contours, local residue limit and half-sum deduction given the contour shift. The absolute convergence, contour shift and traveling-wave estimates are written mathematics. The rational certificate checks the finite lower bound.
