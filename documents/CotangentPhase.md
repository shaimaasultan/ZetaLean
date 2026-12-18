# From the reflected cotangents to a discrete lock

**Result.** An exact midpoint normalization and its derivative lock on one fixed lattice without a quartic factor. The full complex left-contour remainder fails the same lock at arbitrarily large nodes. This latter conclusion is a written proof for the normalization below. It does not decide RH.

## 1. What the cotangents determine

Write $z=s-1/2$, $u=as$, $v=a(1-s)$, $A=\cot u$ and $B=\cot v$. The paper's two angles sum to $a$ and differ by $2az$. The addition formulas give

$$
(B-A)\sin u\sin v=\sin(u-v),\qquad
(B+A)\sin u\sin v=\sin a .
$$

Thus the odd signal furnished by the two cotangents is

$$ J(s)=\sin a\,\frac{B-A}{B+A}=\sin(2az). $$

The ratio is used where defined and the sine gives its entire continuation for $\sin a\ne0$. These identities do not determine a unique spectral normalization. In particular, reflection alone fixes neither a frequency scale nor the amplitude law.

**Direct finite expressions.** On a fixed vertical line, both cotangents are rational in $q=e^{2ias}$, using $\cot u=i(e^{2iu}+1)/(e^{2iu}-1)$. Every nonzero rational combination has a first Laurent term at $q=0$ and at infinity. Along each end its modulus is asymptotic to a positive constant times an exponential of a fixed linear function of $\Im s$. On a left line $\Re s<0$, $|\xi'/\xi(s)|\asymp\log|\Im s|$ at large height by reflection and Stirling. For sufficiently large positive $x$, the factor $|e^{isx}|=e^{-x\Im s}$ therefore prevents absolute convergence on the lower end. Finite rational cotangent formulas alone cannot supply the paper's absolutely converging contour on the entire grid.

## 2. A logarithmic normalization and exact geometric cancellation

Choose the logarithmic derivative of the even profile proportional to the odd signal, with unit amplitude in the angular coordinate. For a scale $b>0$ the equation and initial value are

$$
W_b'(s)/W_b(s)=b\sin(bz),\qquad W_b(1/2)=-1/2.
$$

The literal input angles give $b=2a$. To match a lattice with unit steps in $2az$, convert that phase from turns to radians, giving $b=4\pi a$. Equivalently use the same cotangent identity at $u=a/2+bz/2$, $v=a/2-bz/2$. This is a rescaling of the difference with the sum fixed. It is a modeling choice. The equation has the unique solution

$$
W_b(s)=-\tfrac12\exp(1-\cos(bz)),\qquad
H_b(s)=W_b'(s)=b\sin(bz)W_b(s).
$$

Indeed multiplying the differential equation by the integrating factor $\exp(\cos(bz)-1)$ gives a constant product. Under $s\mapsto1-s$, $W_b$ is even and $H_b$ odd. On the original open unit window for $0<a<1/4$, $W_b$ can be written as the cotangent product times the smooth symmetric multiplier $W_b(s)\tan(as)\tan(a(1-s))$. We use the entire formula for the product outside the window. The multiplier alone need not be regular everywhere. No Fourier quotient or auxiliary interpolation is used.

For the fixed choice $r=a$, $h=1/(2a)$ and $x_n=(n+r)h=1/2+nh$, reflection takes $n$ to $-n$. At $b=4\pi a$,

$$
W_b(x_n)=-1/2,\qquad H_b(x_n)=0\qquad(n\in\mathbb Z).
$$

These are unconditional **input** identities. For the unscaled $b=2a$ the phase on this grid is $n$ radians, so even the first noncentral node has nonzero sine. The [Lean file](../lean/CotangentPhase.lean) checks the cotangent formula, logarithmic derivative, symmetry, node values and nonzero residue at each nonreal xi zero.

## 3. A single contour on every node

Keep the original synthesis $e^{isx}$. For $0<b<\pi$ choose $1/2<Q<\min(1,\pi/(2b))$ and set $c=1/2-Q$. In particular the single concrete example $a=r=1/8$, $h=4$, $b=\pi/2$ allows $Q=2/3$. For $s=1/2+q+it$ with $|q|\le Q$,

$$
|W_b(s)|=\tfrac12\exp(1-\cos(bq)\cosh(bt)),\qquad \cos(bq)\ge m=\cos(bQ)>0.
$$

This gives convergence for every real $x$ on both outer lines, including the extra sine in $H_b$. It also justifies the shift on the [good horizontal edges](../lean/ZetaLogDeriv.lean#L683) by the same completed logarithmic derivative bounds as in [K2](K1_K2.md). Put $L=\xi'/\xi$ and

$$
R(x)=\frac1{2\pi i}\int_{(c)} L(s)H_b(s)e^{isx}\,ds .
$$

The right-line integral equals $R(x)+\sum_\rho m_\rho H_b(\rho)e^{i\rho x}$ with distinct zeros in the sum. Every nonreal coefficient survives since sine has only real zeros and the exponential never vanishes. Only this remainder is tested below.

## 4. Discrete obstruction without a quartic factor

The following argument works for **either** scale $0<b<\pi$ and any fixed positive spacing and offset. It applies, in particular, to the calibrated grid of section 2. It uses only sections 1–3 of [the finite lattice test](DiscreteLock.md), which are independent of the former quartic choice. Here are the details of the replacement estimate.

For large integer $U$ choose $T\in[U,U+1]$ and real coefficients $c_k$ as in that test. Write $s_0=1/2-iT$. The weighted sum $F(y)=\sum_{k=0}^d c_kR(y+kh)$ has integrand $M(s)H_b(s)e^{isy}$, with $M=L\sum c_ke^{ikhs}$. For any **fixed** $B>1$ we can arrange

* $M$ holomorphic and bounded by $U^{O(1)}$ on $c\le\Re s\le1/2$, $|\Im s+T|\le B$.
* $|M(s_0)|\ge\exp(-O(\log U\log\log U))$, and $M(s_0+iv)/M(s_0)=1+o(1)$ uniformly for $|v|\le T^{-1/2}$.
* On the left line at $\Im s=-T+v$, $|M(s)|\le\exp(O((1+|v|)\log U))$.

For large $B$ simply enlarge all disk radii in that earlier proof by $B+5$. The outer and inner radii are still fixed, Stirling and reflection give the same polynomial bounds with new constants, and Jensen still counts $O_B(\log U)$ zeros. The polynomial factors cancel all local poles before the rectangle is moved. No property of the kernel other than analyticity in the rectangle enters these estimates.

Set $X=b\sinh(bT)$, $K=b^2\cosh(bT)$, and choose $x$ the nearest grid point to $X$. For $y=x,x-1$ set $E_y=yT-\cosh(bT)$, so $y-X=O(1)$. We claim

$$
F(y)=\frac{ieX}{4\pi}\sqrt{\frac{2\pi}{K}}\,
M(s_0)e^{iy/2+E_y}(1+o(1)).
\tag{1}
$$

**Outer portions.** Move the segment $|\Im s+T|\le B$ to $\Re s=1/2$. The exponential in the integrand at $s=1/2+q+i(-T+v)$ relative to $e^{E_y}$, apart from the constant $e$, has log modulus

$$
D_q(v)=-yv+\cosh(bT)-\cos(bq)\cosh(b(T-v)).
$$

Choose $B$ sufficiently large depending only on $b,m$. For $v\ge B$, $y\ge X/2$ and $\cosh(bT)\le2X/b$ imply $D_q(v)\le-Xv/4$ once $B\ge8/b$. For $v=-w\le-B$ use $\cosh(b(T+w))\ge(X/b)e^{bw}$ and $y\le2X$. Choose $B$ also so that $2w+2/b-(m/b)e^{bw}\le-w/4$ for all $w\ge B$. Thus both horizontal segments and left tails have $D_q(v)\le-X|v|/4$. This absorbs the bounds on $M$ and the sine factor $O_b(e^{b(T+|v|)})$, leaving an error $O(e^{E_y-c_1 X})$ for some $c_1>0$.

**Central portion.** For $|v|\le B$, $D_0(0)=0$, $D_0'(0)=X-y$ and $D_0''(v)=-b^2\cosh(b(T-v))\le-e^{-bB}K$. Consequently $D_0(v)\le O(|v|)-e^{-bB}Kv^2/2$. Outside $|v|\le K^{-2/5}$ this costs at least a constant times $K^{1/5}$ in the exponent. The polynomial bound on $M$ and the factor $O_b(X)$ from the sine are harmless relative to the claimed main term.

Inside $|v|\le K^{-2/5}$, Taylor's theorem gives $D_0(v)=-Kv^2/2+O(|v|+K|v|^3)=-Kv^2/2+o(1)$ uniformly. Also $b\sin(ib(-T+v))=-iX(1+o(1))$, and $K^{-2/5}<T^{-1/2}$ eventually. Substituting the relative estimate for $M$ and integrating the Gaussian with measure $dv/(2\pi)$ proves (1). The factor $i e X/2$ before integration comes from the sine and $-e/2$ in $W_b$.

**Contradiction.** Real symmetry gives $R(-y)=\overline{R(y)}$. If the complex lock held on every node of the tested block, then $F(x)=\overline{F(x-1)}$. But (1) with the same coefficients at both arguments gives

$$\frac{|F(x-1)|}{|F(x)|}=e^{-T}(1+o(1))\to0.$$

Thus there are failures at arbitrarily large positive nodes. [DiscreteLock.lean](../lean/DiscreteLock.lean) proves the finite implication and the deduction from normalized limits. The estimates establishing (1) are written, not Lean-verified.

This rules out transferring the exact geometric lock through this particular completed-zeta integral. The discrepancy persists without quartic damping. The calculation does not rule out all possible relations between the input and the zeta remainder.
