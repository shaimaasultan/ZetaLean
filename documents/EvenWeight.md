# Even spectral weight on the fixed cotangent lattice

**Conclusion.** The even weight restores oddness of the spectral product. At the first reflected nodes the actual left remainder has imaginary parts of opposite signs, and its real parts differ too. These are unconditional inequalities for the weight and contour below. The argument does not settle RH or address every possible even weight.

## What is held fixed

Use the [cotangent profile](CotangentPhase.md) itself in place of its derivative. Set $a=r=1/8$, $h=4$, $x_n=1/2+4n$, $b=4\pi a=\pi/2$, $z=s-1/2$, and

$$
W(s)=-\tfrac12\exp(1-\cos(bz)),\quad L(s)=\xi'(s)/\xi(s),\quad
R_W(x)=\frac1{2\pi i}\int_{\Re s=-1/6}L(s)W(s)e^{isx}\,ds .
$$

The line runs upward. The same vertical decay as in [CotangentPhase §3](CotangentPhase.md) holds without the derivative's extra sine. The weight is entire, nonzero, and $W(x_n)=-1/2$ at every node. At a zero of multiplicity $m$ the integrand has nonzero residue $mW(\rho)e^{i\rho x}$. The completed function has no poles or zeros at 0 and 1, and its logarithmic derivative has no trivial-zero poles. The shift from $7/6$ to $-1/6$ therefore gives the sum over xi zeros plus this actual left remainder.

## Which cancellation follows from parity?

The product $P=LW$ satisfies $P(1-s)=-P(s)$. In particular the bare product cancels in reflected pairs. Including the original synthesis factor gives, at $s=1/2+it$,

$$
P(s)e^{isx}+P(1-s)e^{i(1-s)x}
=P(s)e^{ix/2}(e^{-tx}-e^{tx}).
$$

For $tx\ne0$ the two real exponential multipliers are unequal. This is the origin of a hyperbolic sine in place of the hyperbolic cosine from the [odd-weight calculation](FirstPair.md). The pointwise identity alone does not exclude cancellation after integration. The bounds below do.

For the entire contour, substitution $s\mapsto1-s$ gives $R_W(x)=-e^{ix}A_W(-x)$, where $A_W$ is the right-line integral. This identity exchanges two lines. It does not identify $R_W(x)$ with $R_W(1-x)$.

## An unconditional test at $x_1=9/2$ and $x_{-1}=-7/2$

Use the estimates in [FirstPair §§2–4](FirstPair.md), which bound $L$ independently of the weight. In their notation $S=\sum_{\Im\rho>0}|\rho-1/2|^{-2}>1/20000$, counting multiplicities. The theta integral excludes zeros through height 5. On the central segment $L(1/2+it)=i\ell(t)$, where $\ell$ is real and odd with $\ell(t)\ge tS/8$ for $0\le t\le4$.

Move only $|\Im s|\le4$ to the central line. Write $w(t)=-W(1/2+it)=\tfrac12 e^{1-\cosh(bt)}>0$. The paired identity yields

$$
R_W(x)=i e^{ix/2}D(x)+E(x),\qquad
D(x)=\frac1\pi\int_0^4 \ell(t)w(t)\sinh(tx)\,dt .
$$

Here $E$ contains both infinite tails and both horizontal joins. On those pieces, $u=|\Im s|\ge4$ and $|\Re z|\le2/3$. Thus $|W(s)|\le\tfrac12\exp(1-e^{1.5u}/4)$. Using $|L(s)|\le100(u+1)^3S$, for $|x|\le9/2$ the absolute integrand is bounded by

$$50(u+1)^3S\exp(1+4.5u-e^{1.5u}/4).$$

This is smaller than the majorant integrated in FirstPair §4, so $|E(x)|<S/10^8$.

Set $A=D(9/2)$ and $B=D(7/2)$. The function $D$ is odd. On $1/2\le t\le1$, $\ell(t)\ge S/16$, $w(t)>1/54$ since $\cosh(2)<4$, and $\sinh(7t/2)>1$. Hence

$$B>\frac{S}{1728\pi}>\frac{S}{7000},\qquad A\ge\frac97 B.$$

The ratio bound follows termwise because $\sinh(v)/v$ increases for $v>0$ by its positive power series. In particular the two main terms are $i A e^{9i/4}$ and $-i B e^{-7i/4}$.

**Imaginary projection.** Both $\cos(9/4)$ and $\cos(7/4)$ are below $-1/16$ by the sine chord inequality applied to the distance from $\pi/2$. Including the errors,

$$
\Im R_W(9/2)<-S/120000<0<S/120000<\Im R_W(-7/2).
$$

**Real projection.** Since $3.14<\pi<3.15$, $\sin(9/4)=\sin(\pi-9/4)>\sin(0.89)>0.772$ by $\sin v\ge v-v^3/6$. Likewise $-\cos(7/4)=\sin(7/4-\pi/2)>\sin(0.17)>0.16$, so $\sin(7/4)<0.99$ by squaring. Therefore

$$
\Re R_W(-7/2)-\Re R_W(9/2)
\ge A\sin(9/4)-B\sin(7/4)-2S/10^8
> B/500-2S/10^8>0.
$$

Neither conclusion uses a zero table or numerical integration. The same imaginary-sign argument applies to other real symmetric even weights that are nonpositive on the central segment and satisfy the same central lower and outer upper bounds on their magnitudes, with the same contour shift justified.

## Verification and scope

[EvenWeight.lean](../lean/EvenWeight.lean) checks spectral oddness, retention of residues, the paired wave identity and the imaginary signs assuming the stated bounds on the main terms and errors. The integral estimates and real-part inequality are written proofs.

As a numerical check, summing the original integrand at $s=-1/6+4ik/N$, $-N\le k\le N$, with weight $4/(2\pi N)$, at $N=128,256$ and repeating on the central line gives the following values to the displayed precision.

| Node | Real part | Imaginary part |
|---|---:|---:|
| $9/2$ | −0.058232344 | −0.047013601 |
| $-7/2$ | −0.023893111 | +0.004328164 |

The failure at this single pair suffices to disprove the proposed all-node cancellation for $W$.
