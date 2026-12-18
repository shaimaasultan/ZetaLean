# Which shifts preserve the alternating lattice test?

## The two screenshots

Write $u=\pi s/4$ and $z=\pi(s-1/2)/2$. Both versions of the sine term are identical, since $\sin(\pi/2+u)=\sin(\pi/2-u)=\cos u$. Where defined, the sum in the last row is

$$e(s)=\csc(2u)-\sqrt2\sec u-\cot^2 z.$$

For odd integers the cotangent product is $-1$. The values repeat modulo 8.

| $s\bmod 8$ | $a$ | $b$ | $c$ | $a+\sqrt2 b+c$ |
|---|---:|---:|---:|---:|
| 1 | 1 | $-\sqrt2$ | $-1$ | $-2$ |
| 3 | $-1$ | $\sqrt2$ | $-1$ | 0 |
| 5 | 1 | $\sqrt2$ | $-1$ | 2 |
| 7 | $-1$ | $-\sqrt2$ | $-1$ | $-4$ |

This explains $-17\equiv7$ and $-13\equiv3$. The sign change inside the sine has no effect. At large nonreal heights $e(s)\to1$ uniformly across the strip since both reciprocal trigonometric functions tend to zero and $\cot^2 z\to-1$. That limit does not bound the alternating transform from below.

## Applying the shifts to the whole transform

Use the [exact cotangent kernel](AlternatingLock.md), $K(x)=\pi(1-1/\cosh(\pi x))/\sinh(\pi x)$, and

$$D(w)=\int_0^\infty K(x)x^{w-1}dx
=(2^{1-w}-1)H(1-w)(1-2^w)\zeta(1-w),\quad H(y)=\pi/\sin(\pi y/2).$$

The integral converges on $\Re w>-1$. Work on $1/2<\Re s<1$, using reflection for the left side.

| Argument $w$ | Zeta argument in $D(w)$ | Consequence |
|---|---|---|
| $1-s$ | $s$ | Keeps the original zero |
| $s$ | $1-s$ | Keeps the reflected zero |
| $s/2$ | $1-s/2$ | Tests a different height |
| $1-s/2$ | $s/2$ | Reflected version of the preceding test |
| $1/2-s$ | $1/2+s$ | Strictly nonzero at every height |
| $s/2-1$ | $2-s/2$ | Strictly nonzero at every height |

The last two arguments satisfy $-1<\Re w<0$. There $\Re(1-w)>1$, the Euler product is nonzero, the powers of two have magnitudes different from one, and $H(1-w)$ is finite and nonzero. The result concerns the shifted transform. Any finite coefficients multiplying $D(s)$ and $D(1-s)$ still give zero at a shared zero. An independent shifted term needs a proved identity connecting it to that same zero.

## Removing the extra lattice zeros

To move the half-step back horizontally, put $w=1+it+z$. As $z$ runs from 0 to $-1/2$, the zeta argument of $D(1-w)$ moves from $1+it$ to the midpoint. At $z=0$ the transform has an artificial zero whenever $t=2k\pi/\log 2$ with nonzero integer $k$. At $t=0$ the zeta pole cancels the elementary zero.

The correction can itself be written as a cotangent. With $L=\log 2$, set

$$F(w)=\frac{w-1}{1-2^{1-w}}D(1-w)
=\frac{w-1}{2}\left[1+i\cot\left(\frac{iL(w-1)}{2}\right)\right]D(1-w).$$

At removable singularities use the following continuation, obtained before evaluating any quotient,

$$F(w)=(2^w-1)H(w)(w-1)\zeta(w),\qquad F(1)=\pi.$$

In $0<\Re w<2$ the zeros of this analytic function are precisely the zeta zeros with their multiplicities. In particular $F(1+it)\ne0$ for every real $t$ by the classical zero-free line, available in Mathlib. [ShiftTest.lean](../lean/ShiftTest.lean) checks the cross-multiplied identity, the zero equivalence and center nonvanishing. The correction removes only the known elementary factor, never dividing by zeta.

## An unconditional radius from the positive kernel

Here is a written bound using just the two real kernel moments $C=D(-7/8)+D(7/8)>0$. Let $w_0=1+it$. Choose $R$ from $5/8,7/8$ so that the circle $|w-w_0|=R$ stays at distance at least $1/8$ from every $1+2k\pi i/L$. This is possible since the spacing exceeds 9 and the radii differ by $1/4$. On that circle $|D(1-w)|\le C$ by splitting the integral at 1. For the nearest lattice point let $a+ib=L(w-1)-2k\pi i$, so $|b|\le\pi$. Then

$$|1-2^{1-w}|=2e^{-a/2}\sqrt{\sinh^2(a/2)+\sin^2(b/2)}
\ \ge\ 2e^{-7L/16}\frac{L}{8\pi}=:m.$$

This uses $|\sinh(a/2)|\ge|a|/2$ and the sine chord inequality. Hence $|F|\le M_t=(|t|+7/8)C/m$ on the circle. If there is a zero at distance $r<R$, the disk Schwarz lemma after moving that zero to the origin gives $|F(w_0)|\le M_t r/R$. Thus

$$\boxed{F(w)\ne0\quad\text{for}\quad |w-w_0|<R|F(w_0)|/M_t.}$$

The radius is positive for each height but the bound deteriorates rapidly because $|H(1+it)|=\pi/\cosh(\pi t/2)$. It is not a half-unit exclusion.

## The precise remaining estimate

For each real $t$, expand $F(w_0+z)=\sum a_n z^n$. All coefficients can be obtained from the actual alternating kernel. Expand $(w-1)D(1-w)$ using the moments $\int K(x)x^{-w_0}(-\log x)^n dx/n!$ and divide the series by $1-2^{1-w}$. At a lattice center first remove the common factor $z$. For the reciprocal let

$$b_0=1/a_0,\qquad b_n=-a_0^{-1}\sum_{j=1}^n a_j b_{n-j}.$$

The needed bound is $\limsup_n |b_n|^{1/n}\le2$ for each $t$. This says exactly that $1/F$ is analytic in every open disk of radius $1/2$ centered at $1+it$. Their union covers the right half of the critical strip, while the critical line itself is a boundary. Thus this estimate is equivalent to the remaining zero exclusion. It is **open**.

One tempting proof by absolute values would require $\sum_{n\ge1}|a_n|2^{-n}<|a_0|$. It fails already at $t=0$. Indeed $F(1)=\pi$ and $F(3/2)/\pi=(2\sqrt2-1)\zeta(3/2)/\sqrt2>2$ by $\zeta(3/2)>\int_1^\infty x^{-3/2}dx=2$. This refutes that sufficient test as a uniform argument. The positive kernel estimate loses precisely the oscillation that the recurrence retains.
