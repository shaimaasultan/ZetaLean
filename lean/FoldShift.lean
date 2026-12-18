import FoldBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! Figure 1 and the symmetric horizontal shift. The shifted distance
calculation treats a single reflected pair before summing logarithms. -/
noncomputable section
open Real
namespace Theorem11.CenteredWave
open CotPhase

theorem gamma_half_sum (s : ℂ) (hs : Complex.sin (π*s) ≠ 0) :
    Complex.Gamma s * Complex.Gamma (1-s) =
      (π:ℂ)/2 * (cot (π*s/2) + cot (π*(1-s)/2)) := by
  have he : Complex.sin (π*s) =
      2 * Complex.sin (π*s/2) * Complex.cos (π*s/2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),
      mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)] using
      Complex.sin_two_mul ((π:ℂ)*s/2)
  rw [he] at hs
  have hc := right_ne_zero_of_mul hs
  have hn := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
  rw [Complex.Gamma_mul_Gamma_one_sub, he, show (π:ℂ)*(1-s)/2 = π/2-π*s/2 by ring,
    CotPhase.cot, CotPhase.cot, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub]
  field_simp
  linear_combination -1 * Complex.sin_sq_add_cos_sq ((π:ℂ)*s/2)

theorem gamma_full_product (s : ℂ) (hs : Complex.sin (π*s) ≠ 0) :
    (Complex.Gamma s * Complex.Gamma (1-s))^2 =
      (π:ℂ)^2 * (1 - cot (π*s)*cot (π*(1-s))) := by
  rw [Complex.Gamma_mul_Gamma_one_sub, show (π:ℂ)*(1-s) = π-π*s by ring,
    CotPhase.cot, CotPhase.cot, Complex.cos_pi_sub, Complex.sin_pi_sub]
  field_simp
  linear_combination -1 * Complex.sin_sq_add_cos_sq ((π:ℂ)*s)

theorem line_discrepancy {u : ℝ} (hu : 0 < u) (hv : u < 1) :
    π*u < π-(1-u^2) := by
  nlinarith [mul_pos (sub_pos.mpr hv) (show 0 < π-1-u by linarith [Real.pi_gt_three])]

/-- Put z = s - 1/2. This keeps both shifted zeta ratios cross-multiplied. -/
theorem shifted_zeta (z : ℂ) (h : feRegular z) (hp : feRegular (z+1)) :
    -(2*(π:ℂ)) * riemannZeta (-z) * riemannZeta z * Complex.cos (π*z/2) =
      z * riemannZeta (1-z) * riemannZeta (z+1) * Complex.sin (π*z/2) := by
  have hn : 2*(π:ℂ) ≠ 0 := mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hz : z ≠ 0 := by simpa using h.1 0
  have he := fe_cosine hp
  rw [show 1-(z+1) = -z by ring, feBase, show -(z+1) = -z + (-1) by ring,
    Complex.cpow_add _ _ hn, Complex.cpow_neg_one, Complex.Gamma_add_one z hz,
    show (π:ℂ)*(z+1)/2 = π*z/2 + π/2 by ring, Complex.cos_add_pi_div_two] at he
  rw [he, fe_cosine h, feBase]
  generalize 2*(π:ℂ) = a at hn ⊢
  field_simp

theorem reflected_inward (s : ℂ) :
    -foldGap (1-s) * (xiSlope (1-s)).re = -foldGap s * (xiSlope s).re := by
  rw [fold_identity, fold_identity, Complex.sub_re, Complex.one_re,
    show π*(1-s.re-1/2) = -(π*(s.re-1/2)) by ring,
    Real.sin_neg, xiSlope_reflect, Complex.neg_re]
  ring

theorem figure_inward (s : ℂ) (hs : Complex.sin (π*s/2) ≠ 0)
    (hc : Complex.cos (π*s/2) ≠ 0) :
    -foldGap s * (cotPair (π/2) s * xiSlope s).re =
      -foldGap s * (xiSlope s).re := by
  rw [figure_one_pair s hs hc, one_mul]

/-- Retain the individual cotangent modulus instead of taking its reciprocal
partner. The multiplier of the gap is positive wherever the sine is nonzero. -/
theorem cot_modulus_gap (s : ℂ) (hs : Complex.sin (π*s/2) ≠ 0) :
    foldGap s = ‖Complex.sin (π*s/2)‖^2 *
      (1 - ‖CotPhase.cot (π*s/2)‖^2) := by
  rw [foldGap, CotPhase.cot, norm_div, div_pow]
  have hn := norm_ne_zero_iff.mpr hs
  field_simp

def pairDist (v d y : ℝ) := ((v-d)^2+y^2)*((v+d)^2+y^2)

theorem shift_difference (v h d y : ℝ) :
    pairDist (v+h) d y - pairDist (v-h) d y =
      8*v*h*(v^2+h^2+y^2-d^2) := by
  unfold pairDist
  ring

theorem shift_reversal {v h : ℝ} (hv : 0 < v) (hh : 0 < h) (d y : ℝ) :
    pairDist (v+h) d y < pairDist (v-h) d y ↔ v^2+h^2+y^2 < d^2 := by
  rw [← sub_neg, shift_difference]
  have he : 8*v*h*(v^2+h^2+y^2-d^2) < 8*v*h*0 ↔ v^2+h^2+y^2-d^2 < 0 :=
    mul_lt_mul_iff_right₀ (by positivity : 0 < 8*v*h)
  simpa only [mul_zero, sub_neg] using he

theorem half_shift {v d : ℝ} (hv : 0 < v) (hd : |d| ≤ 1/2) (y : ℝ) :
    pairDist (v-1/2) d y < pairDist (v+1/2) d y := by
  rw [← sub_pos, shift_difference]
  have hd' : d^2 ≤ (1/2:ℝ)^2 := sq_le_sq.mpr (by simpa using hd)
  have he : 0 < v^2+(1/2:ℝ)^2+y^2-d^2 := by
    nlinarith [sq_pos_of_pos hv, sq_nonneg y]
  positivity

theorem reversal_at_split {d h : ℝ} (hh : 0 < h) (hd : h < d) :
    pairDist (d-h+h) d 0 < pairDist (d-h-h) d 0 := by
  rw [shift_reversal (sub_pos.mpr hd) hh]
  nlinarith [mul_pos hh (sub_pos.mpr hd)]

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.shifted_zeta
#print axioms Theorem11.CenteredWave.gamma_half_sum
#print axioms Theorem11.CenteredWave.gamma_full_product
#print axioms Theorem11.CenteredWave.line_discrepancy
#print axioms Theorem11.CenteredWave.reflected_inward
#print axioms Theorem11.CenteredWave.figure_inward
#print axioms Theorem11.CenteredWave.cot_modulus_gap
#print axioms Theorem11.CenteredWave.half_shift
#print axioms Theorem11.CenteredWave.reversal_at_split
