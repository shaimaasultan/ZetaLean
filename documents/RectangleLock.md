# Opposite-parity Gaussian rectangles at one height

The picture gives the two orientations of $17+10i$ with norm $389$. Keep the odd coordinate first and the even coordinate second. This ordering matters because the fourth angular harmonic is unchanged when they switch. The argument below tests whether the two orientations exclude a reflected zero pair. The exclusion at arbitrary heights remains open.

## 1. A determinant that detects the precise obstruction

Let $c=1/2+it$, $0<v<1/2$, $s=c+v$ and $r=c-v$. In [GaussianBands](GaussianBands.md) the alternating integral is

$$I_1(s)=(2^s-1)\eta(s)M_1(s),\qquad
M_1(s)=2s\pi/\sin(\pi s/2).$$

The prefactor and the cell moment are nonzero in the open strip. A zero there has its horizontal reflection as a zero by conjugation and the functional equation.

Write $O(s)=(1-2^{-s})\zeta(s)$ and $E(s)=2^{-s}\zeta(s)$ for the continued odd and even sums. Their rectangle determinant is

$$R(s,r)=O(s)E(r)-E(s)O(r)=(2^{-r}-2^{-s})\zeta(s)\zeta(r).$$

Since $|2^{-r}|>|2^{-s}|$, the first factor never vanishes for this pair. To retain the actual alternating factors and remove the poles at 1, use

$$P_c(v)=(1-2^{1-s})(1-2^{1-r})R(s,r)
=(2^{-r}-2^{-s})\eta(s)\eta(r).$$

For fixed $c$ this is entire and odd in $v$. At any proposed reflected pair of multiplicity $m$, it vanishes to order exactly $2m$ in $v$. In particular both the value and first derivative must vanish. Conversely a zero at real $0<v<1/2$ already implies such a pair. The determinant is a detector, not an independent constraint on zeta.

## 2. Testing the sign on actual rectangles

First work at $\Re c>1+v$ for absolute convergence of the unweighted expansion. For $a$ odd and $b$ even, the difference of the two orientations in $R$ is

$$a^{-s}b^{-r}-b^{-s}a^{-r}
=2(ab)^{-c}\sinh(v\log(b/a)).$$

Thus equal products synchronize the height phase $e^{-it\log(ab)}$. Equal norms alone do not. In a block $ab=2^k m$, $m$ odd, $k\ge1$, the partner of $(a,2^k d)$ is $(d,2^k a)$ where $ad=m$. Their hyperbolic sines add to

$$2\sinh(vk\log 2)\cosh(v\log(d/a))>0.$$

When $a=d$ the individual term is positive. Every unweighted block of $R$ therefore has a positive coefficient after removing the common phase. Different products still have different phases. Also the positive-coefficient expansion is not absolutely convergent on $\Re c=1/2$.

Now apply the actual [cot–cot weight](GaussianGamma.md), with $u=2\arg(a+ib)/\pi$ and $C(u)=\cot(\pi u)\cot(\pi(1-u))$,

$$\Delta(a,b)=\frac{2}{1-C(u)}
=\frac{8a^2 b^2}{(a^2+b^2)^2}
=2\operatorname{sech}^2(\log(b/a)).$$

For $ab=170$ the entire odd-first list is $(1,170),(5,34),(17,10),(85,2)$. The last two have negative orientation. In fact for every $0<v<1/2$,

$$\boxed{\sum_{ab=170,\ a\ {\rm odd}}\Delta(a,b)\sinh(v\log(b/a))<-v/4.}$$

For $b>a$, convexity of $\sinh$ on the positive axis gives $\sinh(v\log(b/a))\le2v\sinh(\log(b/a)/2)=v(b-a)/\sqrt{170}$. Use $\sqrt{170}>13$. For $(17,10)$ use $-\sinh(v\log(17/10))\le-v\log(17/10)\le-7v/17$. Discard the last negative term. The resulting rational inequality is checked in Lean. The block $ab=2$ has positive sign. Neither block is changed by the extra alternating factors of $P_c$, since their nonconstant terms double a coordinate of a product that was already even.

## 3. An exact inverse using two horizontal shifts

For $\lambda>0$ let the scaled weight be $\Delta_\lambda(a,b)=2\operatorname{sech}^2(\lambda\log(b/a))$. It uses the same cotangent pair with angle $\arctan((b/a)^\lambda)$. In the absolutely convergent expansion of $P_c$, weight each monomial *after* the two alternating factors have been expanded. Call the result $Q_{\lambda,c}(v)$. Its continuation to all heights is explicitly

$$Q_{\lambda,c}(v)=\int_{\mathbb R}\frac{y}{\sinh(\pi y/2)}\,P_c(v+i\lambda y)\,dy.$$

To verify the normalization, $\Delta(1,e^x)=2\operatorname{sech}^2 x$ has Fourier transform $M_1(iy)=2\pi y/\sinh(\pi y/2)$ by the Gaussian beta integral. Fourier inversion gives the displayed formula termwise. The apparent singularity at $y=0$ is removable. The integral is locally uniformly convergent in complex $c,v$ since $\eta$ has at most polynomial growth on bounded vertical strips, while the weight decays exponentially. This growth follows from partial summation for $\Re s>0$ and the functional equation with Stirling on the left. Thus it defines an entire continuation, without summing a divergent double series in the critical strip.

For real $x$ one has $2\operatorname{sech}^2 x(e^{2x}+2+e^{-2x})=8$. Applying it to each monomial and then continuing gives

$$\boxed{Q_{\lambda,c}(v+2\lambda)+2Q_{\lambda,c}(v)+Q_{\lambda,c}(v-2\lambda)=8P_c(v).}$$

The extra half-unit shifts occur at $\lambda=1/4$. The original unscaled weight uses $\lambda=1$. Oddness gives $Q_{\lambda,c}(0)=0$. Choosing $\lambda=v/2$ forces the following exact test for every height and every $0<v<1/2$,

$$I_1(c+v)=0\quad\Longleftrightarrow\quad
Q_{v/2,c}(2v)=-2Q_{v/2,c}(v).$$

Thus the unresolved condition is to exclude this specific negative ratio, including simultaneous zeros of both terms. The inverse identity alone cannot exclude it. One must also respect the $v$ dependence of $\lambda$ if differentiating the test.

Holding $\lambda=v/2$ fixed and differentiating the inverse in its argument gives a second necessary condition at a reflected pair,

$$Q'_{\lambda,c}(2v)+2Q'_{\lambda,c}(v)+Q'_{\lambda,c}(0)=0.$$

## 4. Why weighting cannot simply be assumed to preserve cancellation

Suppose the proposed pair exists and write $P_c(v+h)=A h^{2m}+O(|h|^{2m+1})$ with $A\ne0$. The integral above gives

$$\lim_{\lambda\downarrow0}\lambda^{-2m}Q_{\lambda,c}(v)
=(-1)^m A\int_{\mathbb R}\frac{y^{2m+1}}{\sinh(\pi y/2)}\,dy\ne0.$$

Indeed for $|\lambda y|$ small the normalized integrand is bounded by a constant times $|y|^{2m}$ times the weight. Outside this range the exponential tail dominates the polynomial growth and $\lambda^{-2m}$. Thus at a hypothetical split zero the individual weighted determinant would even be **nonzero** for every sufficiently small positive scale. Its nonvanishing would not yield a contradiction. The inverse combination is essential.

[RectangleLock.lean](../lean/RectangleLock.lean) checks the determinant factor, zero condition, derivative at a common zero, positive pair identity, numerical rectangle algebra, the rational sign bound under the stated input inequalities, and the scalar inverse and cancellation steps. The Fourier integration, analytic continuation, and inequalities leading to the rational bound are written arguments.

## 5. What the prime circle test preserves

For odd $n>1$ admitting a representation, the diagram's criterion works if we count all orbits under signs and coordinate exchange, including axes. A single orbit with coprime coordinates characterizes a prime in this class. Indeed a prime norm forces coprimality and uniqueness by unique factorization in the Gaussian integers. Conversely suppose $z=a+ib$ is primitive with odd composite norm. It cannot be Gaussian prime since an axial Gaussian prime would divide both coordinates. Write $z=AB$ with both factors nonunits. Neither factor can be axial by primitivity or diagonal by oddness. Now $A\bar B$ is in a different orbit since association to $z$ or $\bar z$ would make $B$ or $A$ associate to its own conjugate, forcing an axis or diagonal. This also explains why the axis at 25 counts. An empty circle does not imply compositeness, as 3 shows.

In the product-170 block the norms in order are $28901,1181,389,7229$. **All four are prime.** Thus restricting to prime circles leaves the entire negative block intact. It also retains the positive block at product 2, of norm 5.

There is an exact way to remove common factors. In the raw determinant restrict to $\gcd(a,b)=1$ before applying the alternating factors. Every omitted dilation is by an odd integer $d$, preserves the angle, and contributes the multiplier $d^{-2c}$. Thus for the raw determinant, with or without the angular weight, the full sum equals the primitive sum times

$$D(c)=(1-2^{-2c})\zeta(2c).$$

This holds first by absolute convergence and then meromorphically. The same factor persists after the alternating expansion if primitivity is imposed on the original coordinates, since odd dilations commute with doubling. At $c=1/2+it$, $t\ne0$, the established zero-free line $\Re s=1$ makes $D(c)$ finite and nonzero. Hence the primitive restriction preserves the zero obstruction exactly. At $t=0$ the factor has a pole and the division can introduce zeros. The original integral there is nonzero by strict alternating-series positivity of $\eta$ on the real open strip.

## 6. Positivity at the scale of the proposed pair

At $\lambda=v/2$ the weighted orientation in section 2 simplifies to

$$\Delta_{v/2}(a,b)\sinh(v\log(b/a))=4\tanh((v/2)\log(b/a)).$$

This is odd and strictly increasing in the log ratio. Consequently every raw block has strictly positive coefficient after removing its common phase and positive radial factor. Indeed the paired arguments are $h+u,h-u$ with $h=(v/2)k\log 2>0$, so $\tanh(h+u)>\tanh(u-h)$. A self-pair contributes positively once. Coprimality is preserved by this pairing.

The alternating expansion changes the conclusion even on prime circles. Write $X=2^{-s}, Y=2^{-r}$. The pure powers of two in $P_c$ come from

$$ (Y-X)(1-2X)(1-2Y)/((1-X)(1-Y))
=Y-X-(Y^2-X^2)+\text{terms of degree at least three}.$$

Hence products 2 and 4 have opposite coefficient signs for **every** positive scale, including $v/2$. Their surviving rectangles $(1,2),(1,4)$ have prime norms 5 and 17. Even at the adaptive scale the primitive prime circles cannot supply a common sign for the alternating coefficients. All coefficient statements concern the convergent expansion. They give no sign for its continuation at a critical-strip point.
