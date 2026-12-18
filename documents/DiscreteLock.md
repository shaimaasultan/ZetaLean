# Discrete midpoint symmetry on one fixed lattice

## Result and scope

Fix one admissible pair $(a,r)$ in [K1 and K2](K1_K2.md), once and for all. Put $h=1/(2a)$ and $x_n=(n+r)h$. Use the **same** corrected cotangent companion and left contour at every node, with the original synthesis factor $e^{isx}$. Then

$$
\boxed{\text{For arbitrarily large positive integers }n,\quad R_*(x_n)\ne R_*(1-x_n).}
$$

This concerns equality of complex values, the projection $[R_*(x)-R_*(1-x)]/2$. It gives a negative answer for this particular corrected construction. It does not cover every possible normalization, a real-part-only projection, or the location of the zeros. The argument does not assume RH or its negation.

The proof below is written mathematics. [DiscreteLock.lean](../lean/DiscreteLock.lean) verifies the finite test and the deduction from the two normalized limits. The contour estimates giving those limits are not formalized.

## 1. Why several nodes can test a single lattice

Write $L=\xi'/\xi$, $z=s-1/2$ and

$$
H(s)=-\tfrac12 z\,[\cos(as)\cos(a(1-s))]^2 e^{g(s)-z^4},
\qquad R(x)=R_*(x)=\frac{1}{2\pi i}\int_{(-1/2)}L(s)H(s)e^{isx}\,ds .
$$

Here $g$ is real under conjugation and tends uniformly to zero at either vertical infinity in each bounded vertical strip, as proved in K2. All factors of $LH$ are real under conjugation. Parametrizing the upward line and reversing the real integration variable gives $R(-x)=\overline{R(x)}$ for real $x$.

If the lock holds at $x,x+h,\ldots,x+dh$, every real coefficient vector satisfies

$$
F(x)=\overline{F(x-1)},\qquad F(y)=\sum_{k=0}^d c_k R(y+kh).
$$

Indeed $R(x+kh)=\overline{R(x-1+kh)}$ termwise. In particular the norms must be equal. We construct finite tests for which their ratio tends to zero in the reverse order. Only the test coefficients change. No coefficient is inserted in the definition of the kernel at any node.

## 2. Local bounds at large negative height

Take a large positive integer $U$ and $p=2-iU$. All implied constants may depend on the fixed grid. For each of $f=\xi,\xi'$,

$$
\sup_{|s-p|\le 13}|f(s)/f(p)|\le U^{O(1)}.
$$

For clarity, on the disk of radius 14, reflect by $\xi(s)=\xi(1-s)$ when $\Re s<1/2$. The gamma factor gives $e^{-\pi U/4}$ times at most a fixed power of $U$ by [Stirling's formula](https://dlmf.nist.gov/5.11). Zeta has polynomial growth there by [zeta_growth_strip](../lean/ZetaGrowth.lean) up to real part 5 and absolute convergence farther right. Cauchy's estimate gives the same upper bound for $\xi'$ on radius 13. At $p$, Euler's product bounds $|\zeta(p)|$ above and away from zero, and $\zeta'/\zeta(p)=O(1)$. Stirling gives $|\xi(p)|\ge e^{-\pi U/4}U^{-O(1)}$ and $L(p)=\tfrac12\log U+O(1)$, proving the assertion for both functions.

Jensen's formula therefore gives $O(\log U)$ zeros of each in the disk of radius 11, counted with multiplicity. Choose a common radius $10<b<11$ avoiding zeros on the circle. For each $f$ divide $f(s)/f(p)$ by the product of the factors

$$
B_\alpha(s)=\frac{b(s-\alpha)}{b^2-\overline{(\alpha-p)}(s-p)}
$$

over its zeros inside the circle with multiplicity. The resulting zero-free function $D_f$ has modulus at most $U^{O(1)}$ by the boundary modulus of the factors, and $|D_f(p)|\ge1$. Harnack's inequality applied to $C\log U-\log |D_f|$ gives $|\log|D_f||=O(\log U)$ on radius 8 for sufficiently large fixed $C$. The interior gradient estimate for this harmonic function gives $|D'_f/D_f|=O(\log U)$ on radius 7. On that smaller disk $|B_\alpha(s)|\asymp |s-\alpha|$ and $B'_\alpha/B_\alpha=1/(s-\alpha)+O(1)$ away from the zero. These bounds have absolute constants.

## 3. A polynomial in the lattice shift

Let $Z$ consist of the distinct zeros of $\xi$ inside the circle of radius $b$. Define

$$
Y(s)=e^{ih(s+iU)},\quad
P(y)=\prod_{\rho\in Z}(y-Y(\rho))(y-\overline{Y(\rho)}),
\quad D(s)=P(Y(s)),\quad M(s)=D(s)L(s).
$$

The polynomial is real with degree $d=O(\log U)$. Its coefficients $p_k$ give the test in section 1 by $c_k=p_k e^{-khU}$, because $Y(s)=e^{-hU}e^{ihs}$. Thus **exactly**

$$F(y)=\frac1{2\pi i}\int_{(-1/2)} M(s)H(s)e^{isy}\,ds.$$

The simple poles of $L$ inside the disk are removable in $M$, even at multiple zeros of $\xi$. The polynomial is used only to contradict a proposed equality at every node. Its dependence on zeros introduces no hypothesis on them.

On $|s-p|\le7$, $|M(s)|\le U^{O(1)}$. Indeed the logarithmic derivative formula from section 2 writes $L$ as a sum of $1/(s-\rho)$ with multiplicity plus $O(\log U)$. Each singular term is canceled by the factor $Y(s)-Y(\rho)$, whose quotient by $s-\rho$ is uniformly bounded by the derivative bound on the disk. Each other factor is bounded by a fixed constant.

Choose $T\in[U,U+1]$ at distance at least $\eta=(\log U)^{-2}$ from every $-\Im\alpha$ for zeros of both $\xi$ and $\xi'$ inside the circle. The excluded lengths total $O(1/\log U)$. Set $s_0=1/2-iT$. Each polynomial factor at $s_0$ has modulus at least a fixed positive multiple of $\eta$, since

$$
\big||Y(s_0)|-|Y(\rho)|\big|
=|e^{h(T-U)}-e^{h(-\Im\rho-U)}|\gg_h\eta .
$$

This also covers the conjugated roots. The product estimates for $\xi,\xi'$ in section 2 and the value of $L(p)$ now give

$$
|M(s_0)|\ge \exp[-O(\log U\log\log U)].
$$

For $|s-s_0|\le T^{-1/2}$, the same separations hold with half the lower bounds for large $U$. The logarithmic derivatives of $D,\xi,\xi'$ there are $O_h(\log^3 U)$ by summing the individual factor bounds. Integrating $M'/M$ along a segment proves

$$ M(s_0+iv)=M(s_0)(1+o(1))\qquad (|v|\le T^{-1/2}) $$

uniformly. This argument prevents a zero of $\xi'$ or an accidental polynomial root from annihilating the leading term.

## 4. Separate the two reflected sizes

Take the nearest grid point $x=x_n$ to $4T^3-4a$. For both $y=x$ and $y=x-1$, put $\Delta=y+4a-4T^3=O_h(1)$ and $E_y=-T^4+(y+4a)T$. We prove

$$
F(y)=\frac{i}{64\pi}\sqrt{\frac{\pi}{6}}\, M(s_0)e^{iy/2+E_y}(1+o(1)).
\tag{1}
$$

Move only the portion $|\Im s+T|\le3$ of the left contour to $\Re s=1/2$, joining by horizontal segments. This rectangle is inside $|s-p|\le7$, so no residues are crossed after removal. Write $s=1/2+q+i(-T+v)$, $-1\le q\le0$. The exponential size from the quartic, cosines and synthesis relative to $e^{E_y}$ is bounded by a constant times the exponential of

$$
-v^2((v-2T)^2+2T^2)-\Delta v
+6q^2(T-v)^2-q^4+8a(v-T)_+ .
\tag{2}
$$

This follows by expanding $-(T-v)^4+(y+4a)(T-v)-E_y$ and using $|\cos(as)\cos(a(1-s))|^2\le e^{4a|T-v|}$. The factor $e^g$ is bounded throughout this strip. For $|v|\ge3$ we have $6(T-v)^2\le6(1/3+1/T)^2T^2v^2$. Thus (2) is at most $-T^2v^2$ for large $T$.

On the two horizontal segments $M$ is polynomially bounded. On the original line outside the rectangle,
$|L(s)|\ll\log(2+|\Im s|)$ by reflection and absolute convergence on the right, and $|D(s)|\le \exp[O_h((1+|v|)\log U)]$ by the explicit polynomial. These factors and $|s-1/2|$ are absorbed by half the Gaussian bound above. The segments and outer tails thus contribute $O(e^{E_y-cT^2})$ for some $c>0$. On the new central line $q=0$ the portion $T^{-1/2}\le|v|\le3$ contributes $O(e^{E_y-cT})$ using (2) and the local polynomial bound. Both errors are negligible relative to $e^{E_y}|M(s_0)|$.

For $|v|\le T^{-1/2}$ the cosine product squared is $e^{4a(T-v)}(1+o(1))/16$, since the two cosines are conjugates there. Also $e^{g(s)}=1+o(1)$ and $-z/2=i(T-v)/2$. The remaining real exponent relative to $E_y$ is

$$-6T^2v^2+4Tv^3-v^4-\Delta v=-6T^2v^2+o(1)$$

uniformly. The measure is $dv/(2\pi)$. Substitution $w=Tv$ and the Gaussian integral give (1), using the uniform relative estimate for $M$. All estimates hold for the same test at both arguments.

## 5. Conclusion

Since $E_{x-1}=E_x-T$, equation (1) implies

$$
\frac{|F(x-1)|}{|F(x)|}=e^{-T}(1+o(1))\longrightarrow0 .
$$

For every sufficiently large $U$, at least one of the $d+1=O(\log U)$ consecutive nodes starting at $x$ fails the lock. These blocks start arbitrarily far to the right. For the Lean limit statement take $b_U$ equal to the leading expression in (1) at $x$, giving normalized limits 1 and 0. Finitely many initial choices can be arbitrary.

This is a discrete argument. No density of the sampling set, identity theorem in the spatial variable, or inference from a single zero is used. The obstruction comes from the specific quartic vertical damping together with the uncentered exponential and the midpoint reflection. It rules out using this particular K2 tail to establish the proposed unconditional cancellation.
