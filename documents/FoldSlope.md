# The inward slope with the fixed cotangent kernel

Use the [same kernel](../lean/CotangentPhase.lean) as at offsets 0 and 4. Write $s=1/2+v+it$, $b=\pi/2$ and

$$W(s)=-\tfrac12 e^{1-\cos(b(s-1/2))},\quad
F(s)=\sin(\pi v),\quad A(s)=(-F(s)\Re(\xi'/\xi)(s))_+.$$

Values at the poles do not affect area integrals. Write $\mathcal S=\{|v|<1/2\}$. The requested local integral is $I_D(M)=\int_D\min(M,A)^2\,dA_{\rm area}$. To use the kernel without changing the test, put

$$J(M)=\int_{\mathcal S}|W(s)|^2\min(M,A(s))^2\,dA_{\rm area}.$$

For $M\ge1$ the following is an unconditional **written bound**,

$$\boxed{J(M)\le e^{-540}(1+\log M).}$$

For any compact rectangle $D\subset\mathcal S$ with $|t|\le T$ we have

$$I_D(M)\le 4\exp(2\cosh(bT)-2)J(M).$$

This follows from the exact modulus below. The factor can be very large. The stronger target $J(M)=o(\log M)$ is still open. The small constant in the bound comes from the normalization and rapid decay of $W$.

## 1. Bound the mass used for clipping

Use the [theta estimate and paired product](FirstPair.md#2-bounds-for-the-actual-completed-logarithmic-derivative). For each distinct zero put $\lambda=\rho-1/2=d+i\gamma$, $g=|\gamma|$, $R=|\lambda|^2$, and let $m$ be its multiplicity. There $g>5$, $R>25$ and

$$\sum_{\gamma>0}m\Re\frac{1}{1/4-\lambda^2}=L(1)<1/29,\qquad L=\xi'/\xi.$$

The numerator of each real part after rationalization is $R+1/4-2d^2\ge R-1/4$, and the denominator is at most $(R+1/4)^2$. Each real part therefore exceeds $1/(2R)$. Including both signs of the height gives

$$\sum_\rho a_\rho<4/29<1,\qquad a_\rho=m/R.$$

## 2. Clip before squaring

Use the [reflected pair calculation](FoldBridge.md) on the right, and its reflection on the left. The centered zeros can only decrease the inward slope. In each split pair only the nearer pole can contribute inward, and only when $v^2+(t-\gamma)^2<d^2$. For that pole $|s-\rho|<2|d|<1$. Since $|F|\le1$,

$$A(s)\le\sum_{\rho\ {\rm active}}\frac{m}{|s-\rho|}.$$

Here active means the pole is on the same side as $v$ and satisfies the disk condition. This sum is finite at each point. Grouping the paired product by conjugate quartets justifies dropping the other terms. On the midpoint $A=0$ away from poles.

For $x\le\sum a_i f_i$ with all quantities nonnegative, $a_i>0$ and $\sum a_i\le1$,

$$\min(M,x)^2\le\sum_i a_i\min(M/a_i,f_i)^2.$$

Indeed $\min(M,x)\le\sum_i\min(M,a_i f_i)$ and weighted Cauchy–Schwarz applies. With $f_\rho=R/|s-\rho|$ and $m\ge1$, the result is bounded by

$$\sum_{\rho\ {\rm active}} a_\rho R^2\min(M,1/|s-\rho|)^2.$$

This estimate uses no separation between zeros. [FoldSlope.lean](../lean/FoldSlope.lean) handles the finite inequality and the kernel modulus estimates.

## 3. Use the actual kernel on each active disk

$$|W(s)|=\tfrac12\exp(1-\cos(bv)\cosh(bt))
\le\tfrac12\exp(1-0.7\cosh(bt)).$$

On the active disk $|t|\ge g-1/2$. Thus

$$\cosh(bt)\ge\tfrac12 e^{6.75}e^{1.5(g-5)}
>400(1+1.5(g-5)).$$

Here $e^3>20$ and $e^{0.75}>2$ by the exponential series. Also $R\le g^2+1/4<e^g$ for $g\ge5$ by the quadratic and cubic terms. Hence

$$R^2 |W(s)|^2\le\tfrac14 e^{2g+2-560(1+1.5(g-5))}\le\tfrac14 e^{-548}.$$

After taking this bound extend each integration region to the unit disk about its pole. Polar integration gives $2\pi(1/2+\log M)$ per disk for the clipped inverse distance squared. Summing the nonnegative bounds with weights $a_\rho$ proves the claim.

## 4. Control each doubling of the cutoff separately

Let $d\mu=|W|^2\,dA_{\rm area}$, a finite measure by the strip decay. For any measurable subset $E$ of the strip and a pole with active region $U_\rho$, put $B_\rho=\sup_{U_\rho}|W|$ (zero for an empty region). Integrating the level sets of inverse distance gives

$$\int_{E\cap U_\rho}\frac{d\mu}{|s-\rho|}
\le\int_0^\infty\min(\mu(E),\pi B_\rho^2/y^2)\,dy
=2\sqrt\pi B_\rho\sqrt{\mu(E)}.$$

The disk of radius $1/y$ gives the second entry of the minimum. Split the integral where the two entries agree, with zero cases immediate. Since $RB_\rho\le e^{-274}/2$, section 2 yields, for $E=\{A>u\}$ and $u>0$,

$$u\mu(E)\le\int_E A\,d\mu\le\sqrt\pi e^{-274}\sqrt{\mu(E)}\sum_\rho a_\rho.$$

In particular $u^2\mu(A>u)\le\pi e^{-548}$. This bound applies at every level. If the set is restricted to the complement of a rectangle, only the weights of disks meeting the complement enter the sum. Their total tends to zero along an exhaustion.

Near a pole the slope differs by a bounded amount from $(-m F(\rho)\cos\theta)_+/r$. The model set above level $u$ has area $\pi m^2F(\rho)^2/(4u^2)$ by radial integration. Replacing $u$ by $u\pm O(1)$ brackets the actual set, and the weight tends uniformly to $|W(\rho)|^2$ there. Elsewhere on a fixed compact rectangle away from the poles the slope is bounded. Using the uniform tail estimate just proved,

$$\lim_{u\to\infty}u^2\mu(A>u)=\frac{\pi}{4}\sum_\rho |m_\rho W(\rho)|^2 F(\rho)^2.$$

Integrating $2u\mu(A>u)$ from $M$ to $2M$ gives

$$0\le J(2M)-J(M)\le 2\pi e^{-548}\log 2,\qquad
\lim_{M\to\infty}[J(2M)-J(M)]
=\frac{\pi\log 2}{2}\sum_\rho |m_\rho W(\rho)|^2F(\rho)^2.$$

The missing step is decay of this increment to zero. The existence of the limit means even a sequence of cutoffs with increments tending to zero would suffice.

## 5. Test whether the logarithm can be removed

On a fixed rectangle with zero-free boundary the [local calculation](FoldBridge.md) works with the continuous smooth factor $|W|^2$ frozen at each pole. Its variation is $O(r)$ and costs only a bounded integral. For the entire strip, exhaust by such rectangles. The omitted part divided by $\log M$ for $M\ge e$ is bounded by a constant times the sum of $a_\rho$ for active disks meeting that part. Every fixed active disk within its half-strip stays away from the outer strip boundaries since $|d|<1/2$. Summability makes that tail tend to zero. Therefore

$$\boxed{\lim_{M\to\infty}\frac{J(M)}{\log M}
=\frac{\pi}{2}\sum_{\rho}|p_\rho|^2F(\rho)^2,\qquad
p_\rho=m_\rho W(\rho).}$$

This uses exactly the midpoint residues of the [two-node test](TwoResidues.md). The global limit vanishes precisely when every local test passes. Each reflected pair adds two equal contributions. The decay bound controls the tail, but no tail estimate can remove a nonzero term at a fixed height.

To check the scope of a symmetry argument, take the entire polynomial with simple roots $1/2\pm1/4\pm6i$ in all four combinations. It has midpoint and conjugation symmetry. Keep the same $W$, lattice and fold, replacing only $\xi$ in the logarithmic derivative. Each root has $F^2=1/2$ and equal kernel modulus, giving limit $\pi|W(3/4+6i)|^2>0$. The same clipping proof applies since the four weights sum to less than one. Thus kernel calibration, reflection and fast decay alone allow logarithmic growth. Excluding it for the actual completed zeta function requires additional information about its interaction with the kernel.
