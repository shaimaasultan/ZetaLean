import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Frobenius on the two classes and the real projection used by the lattice. -/
namespace Theorem11.PrimeMirror
section
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

theorem gaussian_action (j : R) (hj : j^2 = -1) (x y : ℤ) :
    ((x:R) + (y:R)*j)^p =
      (x:R) + (y:R)*(((-1:R)^(p/2))*j^(p%2)) := by
  have hjp : j^p = (-1:R)^(p/2)*j^(p%2) := by
    calc
      j^p = j^(2*(p/2)+p%2) := by rw [Nat.div_add_mod]
      _ = _ := by rw [pow_add, pow_mul, hj]
  have hx : (x:R)^p = (x:R) := map_intCast (frobenius R p) x
  have hy : (y:R)^p = (y:R) := map_intCast (frobenius R p) y
  rw [add_pow_char, mul_pow, hx, hy, hjp]

theorem inert (j : R) (hj : j^2 = -1) (x y : ℤ) (hp : p%4 = 3) :
    ((x:R)+(y:R)*j)^p = (x:R)-(y:R)*j := by
  have he : p/2 = 2*(p/4)+1 := by omega
  rw [gaussian_action j hj, he, show p%2 = 1 by omega,
    pow_add, pow_mul, neg_one_sq, one_pow, pow_one, pow_one]
  ring

theorem split_fixed (j : R) (hj : j^2 = -1) (x y : ℤ) (hp : p%4 = 1) :
    ((x:R)+(y:R)*j)^p = (x:R)+(y:R)*j := by
  have he : p/2 = 2*(p/4) := by omega
  rw [gaussian_action j hj, he, show p%2 = 1 by omega,
    pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
end

open Real

theorem mirror_even (a : ℝ) : Real.cos (4*(-a)) = Real.cos (4*a) := by
  rw [mul_neg, Real.cos_neg]

theorem paired_coefficient (a b u v : ℂ) :
    a*u+b*v = ((a+b)*(u+v)+(a-b)*(u-v))/2 := by ring

theorem common_frequency (a b u : ℂ) :
    a*u+b*u = (a+b)*u := by ring

theorem angular_error {x a c : ℝ} (hx : 0 < x)
    (ha : |a-1| ≤ 8/x^2) (hc : |c| ≤ 1)
    {b : ℝ} (hb : |b-c| ≤ 4/(3*x^2)) :
    |b-c*a| ≤ 10/x^2 := by
  calc
    |b-c*a| = |(b-c)-c*(a-1)| := by congr 1; ring
    _ ≤ |b-c| + |c*(a-1)| := abs_sub _ _
    _ ≤ 4/(3*x^2)+1*(8/x^2) := by
      rw [abs_mul]
      exact add_le_add hb (mul_le_mul hc ha (abs_nonneg _) zero_le_one)
    _ ≤ _ := by field_simp; norm_num

end Theorem11.PrimeMirror
#print axioms Theorem11.PrimeMirror.inert
#print axioms Theorem11.PrimeMirror.split_fixed
#print axioms Theorem11.PrimeMirror.mirror_even
#print axioms Theorem11.PrimeMirror.angular_error
