import GammaLock

/-! Rectangle pairing for the odd-even determinant in RectangleLock.md. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def oddPart (s : ℂ) := (1-(2:ℂ)^(-s))*riemannZeta s
def evenPart (s : ℂ) := (2:ℂ)^(-s)*riemannZeta s
def rectangle (s r : ℂ) := oddPart s * evenPart r - evenPart s * oddPart r

theorem rectangle_factor (s r : ℂ) :
    rectangle s r = ((2:ℂ)^(-r)-(2:ℂ)^(-s))*riemannZeta s*riemannZeta r := by
  unfold rectangle oddPart evenPart
  ring

theorem rectangle_zeros {s r : ℂ} (h : r.re < s.re) :
    rectangle s r = 0 ↔ riemannZeta s = 0 ∨ riemannZeta r = 0 := by
  have hm (u : ℂ) : ‖(2:ℂ)^(-u)‖ = (2:ℝ)^(-u.re) := by
    simpa using Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) (-u)
  have hh : ‖(2:ℂ)^(-s)‖ < ‖(2:ℂ)^(-r)‖ := by
    rw [hm,hm]
    exact Real.strictMono_rpow_of_base_gt_one (by norm_num) (neg_lt_neg h)
  have hn : (2:ℂ)^(-r)-(2:ℂ)^(-s) ≠ 0 :=
    sub_ne_zero.mpr (fun he => hh.ne (congrArg (fun z : ℂ => ‖z‖) he.symm))
  rw [rectangle_factor, mul_assoc, mul_eq_zero, or_iff_right hn, mul_eq_zero]

theorem rectangle_double (s r : ℂ) (hs : riemannZeta s = 0)
    (hr : riemannZeta r = 0) (ds : DifferentiableAt ℂ riemannZeta s)
    (dr : DifferentiableAt ℂ riemannZeta r) :
    HasDerivAt (fun u : ℂ => rectangle (s+u) (r-u)) 0 0 := by
  simp_rw [rectangle_factor, mul_assoc]
  have f : DifferentiableAt ℂ (fun u : ℂ => (2:ℂ)^(-(r-u))-(2:ℂ)^(-(s+u))) 0 := by
    fun_prop (disch := norm_num)
  have h₁ : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (s+u)) 0 := by
    apply DifferentiableAt.comp 0 (g := riemannZeta) (f := fun u : ℂ => s+u)
    · simpa using ds
    · fun_prop
  have h₂ : DifferentiableAt ℂ (fun u : ℂ => riemannZeta (r-u)) 0 := by
    apply DifferentiableAt.comp 0 (g := riemannZeta) (f := fun u : ℂ => r-u)
    · simpa using dr
    · fun_prop
  simpa [hs, hr] using f.hasDerivAt.mul (h₁.hasDerivAt.mul h₂.hasDerivAt)

theorem pair_strict {h : ℝ} (hp : 0 < h) (u : ℝ) :
    0 < Real.sinh (h+u) + Real.sinh (h-u) := by
  rw [Real.sinh_add, Real.sinh_sub]
  linarith [mul_pos (Real.sinh_pos_iff.mpr hp) (Real.cosh_pos u)]

def rectangleWeight (a b : ℝ) := 8*a^2*b^2/(a^2+b^2)^2

theorem rectangle_389 :
    17^2+10^2 = (389:ℕ) ∧
    rectangleWeight 17 10 = 231200/151321 ∧
    rectangleWeight 10 17 = rectangleWeight 17 10 := by
  norm_num [rectangleWeight]

theorem product_170 {v a b c d : ℝ} (hv : 0 < v)
    (ha : a ≤ 169*v/13) (hb : b ≤ 29*v/13)
    (hc : c ≤ -(7/17)*v) (hd : d ≤ 0) :
    rectangleWeight 1 170*a + rectangleWeight 5 34*b +
    rectangleWeight 17 10*c + rectangleWeight 85 2*d < -v/4 := by
  norm_num [rectangleWeight]
  linarith

/-- Restoring the unweighted rectangle requires both translated weights. -/
theorem undo_weight (x : ℝ) :
    (2/(Real.cosh x)^2) * (Real.exp (2*x) + 2 + Real.exp (-(2*x))) = 8 := by
  have he : Real.exp (2*x) + 2 + Real.exp (-(2*x)) = 4 * Real.cosh x ^ 2 := by
    rw [Real.cosh_eq, two_mul, neg_add, Real.exp_add, Real.exp_add]
    have hp : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  rw [he]
  have hp := Real.cosh_pos x
  field_simp
  ring

private theorem test_norm (n : ℕ) (hn : 2 ≤ n) (hu : n < 171^2)
    (h : ∀ j : Fin 171, 2 ≤ j.val → ¬ j.val ∣ n) : Nat.Prime n := by
  refine Nat.prime_def_le_sqrt.mpr ⟨hn, fun m hm hle => ?_⟩
  exact h ⟨m, lt_of_le_of_lt hle (Nat.sqrt_lt.mpr (by simpa [pow_two] using hu))⟩ hm

set_option maxRecDepth 4096 in
theorem prime_norms :
    Nat.Prime (1^2+170^2) ∧ Nat.Prime (5^2+34^2) ∧
    Nat.Prime (17^2+10^2) ∧ Nat.Prime (85^2+2^2) := by
  refine ⟨test_norm _ ?_ ?_ ?_, test_norm _ ?_ ?_ ?_, test_norm _ ?_ ?_ ?_, test_norm _ ?_ ?_ ?_⟩
  all_goals decide +kernel

theorem adaptive_weight (x : ℝ) :
    2 / Real.cosh x ^ 2 * Real.sinh (2*x) = 4 * Real.tanh x := by
  rw [Real.sinh_two_mul, Real.tanh_eq_sinh_div_cosh]
  have hp := Real.cosh_pos x
  field_simp
  ring

theorem opposite_at_pair (f : ℂ → ℂ) (c v factor : ℂ)
    (h : f (2*v)+2*f v+f 0 = 8*(factor * rectangle (c+v) (c-v)))
    (h0 : f 0 = 0) (hz : riemannZeta (c+v) = 0) :
    f (2*v) = -2*f v := by
  rw [rectangle_factor, hz, mul_zero, zero_mul, mul_zero, mul_zero, h0, add_zero] at h
  linear_combination h

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.prime_norms
#print axioms Theorem11.CenteredWave.adaptive_weight
#print axioms Theorem11.CenteredWave.undo_weight
#print axioms Theorem11.CenteredWave.opposite_at_pair
#print axioms Theorem11.CenteredWave.rectangle_zeros
#print axioms Theorem11.CenteredWave.rectangle_double
#print axioms Theorem11.CenteredWave.pair_strict
#print axioms Theorem11.CenteredWave.rectangle_389
#print axioms Theorem11.CenteredWave.product_170
