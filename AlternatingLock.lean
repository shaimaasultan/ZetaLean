import GammaLock

/-! Scale subtraction for the cotangent lattice and a finite exclusion test.
The Mellin and Taylor arguments supplying the bounds are in AlternatingLock.md. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def latticeB (x : ℝ) := 1/x - π / Real.sinh (π*x)

theorem scale_formula {x : ℝ} (hx : 0 < x) :
    2*latticeB (2*x)-latticeB x =
      π / Real.sinh (π*x) * (1 - 1 / Real.cosh (π*x)) := by
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  have hc := Real.cosh_pos (π*x)
  rw [latticeB, latticeB, show π*(2*x) = 2*(π*x) by ring, Real.sinh_two_mul]
  field_simp
  ring

theorem scale_pos {x : ℝ} (hx : 0 < x) :
    0 < 2*latticeB (2*x)-latticeB x := by
  rw [scale_formula hx]
  have hs := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  have hc := Real.one_lt_cosh.mpr (mul_pos Real.pi_pos hx).ne'
  exact mul_pos (div_pos Real.pi_pos hs)
    (sub_pos.mpr ((div_lt_iff₀ (Real.cosh_pos _)).mpr (by linarith)))

def scaleValue (s : ℂ) :=
  ((2:ℂ)^(1-s)-1) * halfGamma (1-s) * eta (1-s)

theorem both_vanish {s : ℂ} (h : feRegular s) (hz : riemannZeta s = 0) :
    scaleValue s = 0 ∧ scaleValue (1-s) = 0 := by
  have hr := (fe_zero_obstruction h hz).1
  simp [scaleValue, eta, hr, hz]

/-- Apply a horizontal interval certificate without dividing by a zeta value. -/
theorem balance_from_certificate {s : ℂ} (h : feRegular s)
    (hz : riemannZeta s = 0) (hx : s.re ∈ Set.Ioo (0:ℝ) 1)
    (certificate : s.re ≠ 1/2 →
      0 < (scaleValue s - conj (scaleValue (1-s))).re / (2*(s.re-1/2))) :
    ‖tailValue s‖ = ‖tailValue (1-s)‖ := by
  have hm : s.re = 1/2 := by
    by_contra hn
    have he := certificate hn
    obtain ⟨hl,hr⟩ := both_vanish h hz
    simp [hl,hr] at he
  rw [(tail_at_zero h hz).1, (tail_at_zero h hz).2, eq_comm, half_balance,
    gap_zero hx]
  exact hm

/-- A first-order approximation in q = 4d² with an error of order q².
The coefficient lower bound is uniform in the unknown q. -/
theorem projected_bound {a b : ℂ} {q C : ℝ} (hq : 0 < q) (hu : q < 1)
    (hc : 0 ≤ C) (hr : ‖a + (q:ℂ)*b‖ ≤ q^2*C) :
    ‖a‖ ≤ q*(‖b‖+C) := by
  calc
    ‖a‖ = ‖a + (q:ℂ)*b - (q:ℂ)*b‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖a + (q:ℂ)*b‖ + ‖(q:ℂ)*b‖ := norm_sub_le _ _
    _ ≤ q*(‖b‖+C) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
      nlinarith [mul_nonneg (show 0 ≤ q-q^2 by nlinarith) hc]

theorem two_moments {a b c e : ℂ} {q C : ℝ}
    (he : ‖a + (q:ℂ)*b‖ ≤ q^2*C) (ho : ‖c + (q:ℂ)*e‖ ≤ q^2*C) :
    ‖a*e-c*b‖ ≤ q^2*C*(‖e‖+‖b‖) := by
  rw [show a*e-c*b = (a+(q:ℂ)*b)*e-(c+(q:ℂ)*e)*b by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ho (norm_nonneg _))

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.scale_pos
#print axioms Theorem11.CenteredWave.both_vanish
#print axioms Theorem11.CenteredWave.balance_from_certificate
#print axioms Theorem11.CenteredWave.projected_bound
#print axioms Theorem11.CenteredWave.two_moments
