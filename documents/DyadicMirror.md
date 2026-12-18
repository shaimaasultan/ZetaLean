# Collective cancellation with the primitive cotangent lattice

Fix $c=1/2+it$, $t\ne0$, $0<v<1/2$, $s=c+v$, $r=c-v$ and $\lambda=v/2$. Use $P,Q$ from [RectangleLock](RectangleLock.md). Put $O(w)=(1-2^{-w})\zeta(w)$ and $D(c)=O(2c)$. A superscript $*$ divides by $D(c)$, removing the common odd divisor before the alternating expansion. This is legitimate since $\zeta(1+2it)\ne0$. The case $t=0$ is already excluded by positivity of the alternating series.

## 1. Sum all powers of two at once

Take $X=2^{-s},Y=2^{-r}$ and $W=(1-X)(1-Y)$. For each odd $m$ put

$$A_v(m)=\sum_{ad=m,\ (a,d)=1}(d/a)^v
=\prod_{p^e\parallel m}(p^{ev}+p^{-ev}).$$

Each prime power goes entirely to one coordinate. In the region of absolute convergence the odd primitive factor is therefore

$$F_v(w)=\sum_{m\ {\rm odd}} A_v(m)m^{-w}
=\frac{O(w+v)O(w-v)}{O(2w)},\qquad \Re w>1+v.$$

The quotient continues this function. Define

$$B=\frac{(Y-X)(1-2X)(1-2Y)}{W}.$$

The exact two-shift test satisfies

$$Q^*_{\lambda,c}(2v)+2Q^*_{\lambda,c}(v)=8P_c^*(v)=8B F_v(c).$$

This grouping also works **within each odd product**. For an ordered primitive pair $(a,d)$ expand $B$ in $X,Y$. The monomial $X^iY^j$ uses the ratio $L=2^jd/(2^ia)$. At argument $u$ the dependence is $L^u$. The three shifts at $2v,v,0$ multiply the common radial factor by

$$2\operatorname{sech}^2((v/2)\log L)(L^{2v}+2L^v+1)=8L^v.$$

The zero-argument terms cancel by exchanging $(a,i)$ with $(d,j)$ since $B$ is antisymmetric. All three weighted sums at fixed $m$ converge absolutely even at the midpoint, by the displayed positive majorant and $|X|,|Y|<1$. Hence their combined contribution is exactly $8B A_v(m)m^{-c}$. This does not justify summing over $m$ without a cutoff.

On the midpoint $2X\bar Y=2Y\bar X=1$. Consequently

$$B=(Y-X)4XY\,\frac{\bar W}{W},\qquad
|B|=2|Y-X|=2\sqrt2\sinh(v\log 2).$$

Every odd product survives the entire alternating sum over powers of two. After division by the common factor $8B$, its phase is exactly $e^{-it\log m}$. The two-shift combination is essential for this conclusion. [DyadicMirror.lean](../lean/DyadicMirror.lean) checks the phase and magnitude algebra under the displayed mirror hypotheses.

## 2. A convergent collective test at the midpoint

Use the cumulative mirror cell

$$K(x)=\frac1{1+x^2},\qquad -4xK'(x)=\Delta(1,x),\qquad
H(z)=\int_0^\infty K(x)x^{z-1}dx=\frac{\pi}{2\sin(\pi z/2)}$$

for $0<\Re z<2$ by the beta integral. This cutoff acts on the product only. The angular scale remains $v/2$. Let $z_\pm=1\pm v-c$ and

$$C_\pm=\frac{O(1\pm2v)}{2O(2\pm2v)}H(z_\pm).$$

For every fixed admissible $v,t$, every positive integer $J$, and $N\to\infty$,

$$\boxed{\sum_{m\ {\rm odd}} A_v(m)m^{-c}K(m/N)
-C_+N^{z_+}-C_-N^{z_-}
=F_v(c)+O_{v,t,J}((\log N)^{-J}).}$$

Both corrections are necessary for this cutoff. They come from the poles at $1+v$ and $1-v$ of the odd primitive quotient. The estimate is pointwise and gives no uniform positive lower bound.

**Proof.** Mellin inversion on $\Re z=1$ represents the sum by the integral of $H(z)N^z F_v(c+z)$ divided by $2\pi i$. Subtract $F_v(c)$ inside the integrand and add back $F_v(c)K(1/N)$. Move the difference integral to $\Re z=0$. At zero the difference cancels the pole of $H$. The only crossed residues are the two displayed corrections since $O$ has residue $1/2$ at 1 and the reciprocal denominator is regular on $\Re(2c+2z)\ge1$, with a zero at 1.

Here are details controlling the boundary. On bounded strips with real part bounded away from zero, $\zeta$ and each fixed derivative grow at most polynomially for large imaginary part by differentiating $s/(s-1)-s\int_1^\infty\{x\}x^{-s-1}dx$. For $T=2+|u|$ large and $1<\sigma\le3$, the Euler product and $3+4\cos x+\cos 2x\ge0$ give

$$1\le \zeta(\sigma)^3|\zeta(\sigma+iu)|^4|\zeta(\sigma+2iu)|.$$

At $\sigma=1+T^{-8}$ this gives a lower bound $\gg T^{-25/4}$. Moving to any point between this line and 1 costs $O(T^{-7})$ by the derivative bound. Farther right the same inequality gives at least the same lower bound. Thus the reciprocal and its fixed derivatives have polynomial growth up to the boundary. On compact intervals the same inequality as $\sigma\downarrow1$ precludes any zero at $1+iu$ for $u\ne0$ since a zero would make the right side $O(\sigma-1)$. The odd Euler factor is bounded away from zero there.

Exponential decay of $H$ now kills the horizontal contour edges. The boundary amplitude $H(iy)(F_v(c+iy)-F_v(c))$ is smooth and all its derivatives are integrable. Integrating against $e^{iy\log N}$ by parts $J$ times gives the error above, with $K(1/N)=1+O(N^{-2})$.

## 3. Keep the alternating factors inside the cutoff

There is an equivalent formula without subtracting large powers. Write $B(X,Y)=\sum b_{ij} X^iY^j$ using the rational function in section 1. Define

$$S_N=\sum_{m\ {\rm odd}}\sum_{i,j\ge0}
A_v(m)m^{-c}b_{ij} X^iY^j K(2^{i+j}m/N).$$

Each finite-scale series is absolutely convergent by $K(x)\le x^{-1}$. Its Mellin integrand replaces $F_v(c+z)$ by

$$G(c+z),\qquad G(w)=\frac{(2^{-(w-v)}-2^{-(w+v)})\eta(w+v)\eta(w-v)}{O(2w)}.$$

The two poles cancel exactly because $\eta$ is entire. The same boundary argument yields

$$S_N=B F_v(c)+O_{v,t,J}((\log N)^{-J}).$$

In particular $8S_N$ is the cumulative-cell limit test for the adaptive two-shift combination. Moving the cutoff past the powers of two without the two corrections in section 2 would change the result.

**Remaining obligation.** Prove $\liminf_{N\to\infty}|S_N|>0$ for each admissible pair. The mirror calculation removes cancellation inside every fixed odd product. It gives no lower bound for the residual sum across different odd products. The Mellin estimates and infinite sums here are written proofs, separate from the Lean algebra.
