import AlternatingLock

noncomputable section
open Real
namespace Theorem11.CenteredWave

theorem sine_variations (s : ℂ) :
    Complex.sin (π/2*(1+s/2)) = Complex.sin (π/2*(1-s/2)) := by
  rw [show (π:ℂ)/2*(1+s/2) = π/2+π*s/4 by ring,
    show (π:ℂ)/2*(1-s/2) = π/2-π*s/4 by ring,
    Complex.sin_pi_div_two_sub, Complex.sin_add, Complex.sin_pi_div_two,
    Complex.cos_pi_div_two]
  ring

theorem centered_cot (s : ℂ) :
    CotPhase.cot (π/2*(s-1/2)) * CotPhase.cot (π/2*(1/2-s)) =
      -(CotPhase.cot (π/2*(s-1/2)))^2 := by
  rw [show (π:ℂ)/2*(1/2-s) = -(π/2*(s-1/2)) by ring,
    CotPhase.cot, CotPhase.cot, Complex.cos_neg, Complex.sin_neg, div_neg]
  ring

theorem two_ne_one {w : ℂ} (h : w.re ≠ 0) : (2:ℂ)^w ≠ 1 := by
  have he := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ)<2) w
  rw [Complex.ofReal_ofNat] at he
  intro hw
  rw [hw, norm_one] at he
  have hh : (2:ℝ)^w.re = (2:ℝ)^(0:ℝ) := by rw [Real.rpow_zero, he]
  exact h ((Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective hh)

theorem shifted_nonzero {w : ℂ} (hl : -1 < w.re) (hr : w.re < 0) :
    scaleValue w ≠ 0 := by
  have hp : 1 < (1-w).re := by simp; linarith
  have hsin : Complex.sin (π*(1-w)/2) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
    have hi := congrArg Complex.re hk
    norm_num [Complex.mul_re] at hi
    have h₁ : 0 < (k:ℝ) := by
      by_contra! hn
      nlinarith [Real.pi_pos, mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le]
    have h₂ : (k:ℝ) < 1 := by
      by_contra! hn
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hn Real.pi_pos.le]
    have hu : 0 < k := by exact_mod_cast h₁
    have hv : k < 1 := by exact_mod_cast h₂
    omega
  rw [scaleValue, half_gamma, eta, show 1-(1-w) = w by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (two_ne_one (by linarith)))
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hsin))
    (mul_ne_zero (sub_ne_zero.mpr (two_ne_one hr.ne).symm)
      (riemannZeta_ne_zero_of_one_lt_re hp))

theorem both_shifts {s : ℂ} (hl : 1/2 < s.re) (hr : s.re < 1) :
    scaleValue (1/2-s) ≠ 0 ∧ scaleValue (s/2-1) ≠ 0 := by
  constructor <;> apply shifted_nonzero <;> norm_num <;> linarith

theorem homogeneous_lock {s : ℂ} (h : feRegular s) (hz : riemannZeta s = 0)
    (a b : ℂ) : a * scaleValue s + b * scaleValue (1-s) = 0 := by
  obtain ⟨h₁,h₂⟩ := both_vanish h hz
  rw [h₁,h₂,mul_zero,mul_zero,zero_add]

/-- Remove the artificial zeros of the alternating factor. At 1 use the
residue-one continuation, since Lean's zeta is assigned a finite value there. -/
def clean (w : ℂ) :=
  ((2:ℂ)^w-1) * halfGamma w * (if w = 1 then 1 else (w-1)*riemannZeta w)

theorem clean_cross (w : ℂ) :
    (1-(2:ℂ)^(1-w))*clean w = (w-1)*scaleValue (1-w) := by
  by_cases hw : w = 1
  · simp [hw]
  rw [clean, if_neg hw, scaleValue, sub_sub_cancel, eta]
  ring

theorem clean_zero_iff {w : ℂ} (hl : 0 < w.re) (hr : w.re < 2) :
    clean w = 0 ↔ riemannZeta w = 0 := by
  have hs : Complex.sin (π*w/2) ≠ 0 := by
    intro hz
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp hz
    have hi := congrArg Complex.re hk
    norm_num [Complex.mul_re] at hi
    have h₁ : 0 < (k:ℝ) := by
      by_contra! hn
      nlinarith [Real.pi_pos, mul_nonpos_of_nonpos_of_nonneg hn Real.pi_pos.le]
    have h₂ : (k:ℝ) < 1 := by
      by_contra! hn
      nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right hn Real.pi_pos.le]
    have hu : 0 < k := by exact_mod_cast h₁
    have hv : k < 1 := by exact_mod_cast h₂
    omega
  have hf : ((2:ℂ)^w-1)*halfGamma w ≠ 0 := by
    rw [half_gamma]
    exact mul_ne_zero (sub_ne_zero.mpr (two_ne_one hl.ne'))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hs)
  rw [clean, mul_eq_zero, or_iff_right hf]
  by_cases hw : w = 1
  · rw [if_pos hw]
    simp [riemannZeta_ne_zero_of_one_le_re (by simp [hw] : 1 ≤ w.re)]
  rw [if_neg hw, mul_eq_zero, or_iff_right (sub_ne_zero.mpr hw)]

theorem clean_center {w : ℂ} (h : w.re = 1) : clean w ≠ 0 := by
  rw [Ne, clean_zero_iff (by linarith) (by linarith)]
  exact riemannZeta_ne_zero_of_one_le_re h.ge

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.clean_cross
#print axioms Theorem11.CenteredWave.clean_center
#print axioms Theorem11.CenteredWave.sine_variations
#print axioms Theorem11.CenteredWave.centered_cot
#print axioms Theorem11.CenteredWave.both_shifts
#print axioms Theorem11.CenteredWave.homogeneous_lock
