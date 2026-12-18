import AlternatingLock

noncomputable section
open Real
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def imageSum (s : ℂ) :=
  halfGamma s / π + (-1) / Complex.sin (π*s/2) +
  (CotPhase.cot (π*s/2) * CotPhase.cot (π/2*(s/2-1)) + 1/2)

theorem image_simplify (s : ℂ) :
    imageSum s = CotPhase.cot (π*s/2) * CotPhase.cot (π/2*(s/2-1)) + 1/2 := by
  have hp := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [imageSum, half_gamma, div_right_comm, div_self hp, neg_div, add_neg_cancel, zero_add]

theorem image_odd (n : ℤ) : imageSum (2*n+1) = 1/2 := by
  have he : (π:ℂ)*(2*n+1)/2 = n*π+π/2 := by ring
  rw [image_simplify, he, CotPhase.cot, Complex.cos_add, Complex.cos_pi_div_two,
    Complex.sin_int_mul_pi]
  simp

def sineFactor (s : ℂ) :=
  2 * (2*(π:ℂ))^(-s) * Complex.Gamma s * Complex.sin (π*s/2)

/-- Functional equation without cancellation of either zeta value. -/
theorem scale_reflection {s : ℂ} (h : feRegular s)
    (hs : Complex.sin (π*s/2) ≠ 0) (hc : Complex.cos (π*s/2) ≠ 0) :
    scaleValue s = sineFactor s * scaleValue (1-s) := by
  rw [scaleValue, scaleValue, show 1-(1-s) = s by ring,
    half_gamma, half_gamma, show (π:ℂ)*(1-s)/2 = π/2-π*s/2 by ring,
    Complex.sin_pi_div_two_sub, eta, eta, show 1-(1-s) = s by ring,
    fe_cosine h, feBase, sineFactor]
  generalize Complex.cos (π*s/2) = C at hc ⊢
  generalize Complex.sin (π*s/2) = S at hs ⊢
  field_simp
  ring

theorem channel_gap (a b : ℂ) :
    ((a+b) * conj (a-b)).re = ‖a‖^2 - ‖b‖^2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem scale_gap {s : ℂ} (h : feRegular s)
    (hs : Complex.sin (π*s/2) ≠ 0) (hc : Complex.cos (π*s/2) ≠ 0) :
    ((scaleValue s + conj (scaleValue (1-s))) *
      conj (scaleValue s - conj (scaleValue (1-s)))).re =
      (‖sineFactor s‖^2-1)*‖scaleValue (1-s)‖^2 := by
  rw [channel_gap, Complex.norm_conj, scale_reflection h hs hc, norm_mul]
  ring

theorem channel_zero_iff {a b : ℂ}
    (h : ‖a‖ = ‖b‖ → b = 0) :
    a+b = 0 ↔ a-b = 0 := by
  constructor
  · intro hp
    have ha := eq_neg_of_add_eq_zero_left hp
    have hb := h (by rw [ha, norm_neg])
    simp [ha,hb]
  · intro hm
    have ha := sub_eq_zero.mp hm
    have hb := h (by rw [ha])
    simp [ha,hb]

theorem shared_zero {s : ℂ} (h : feRegular s)
    (hs : Complex.sin (π*s/2) ≠ 0) (hc : Complex.cos (π*s/2) ≠ 0)
    (hb : 1 < ‖sineFactor s‖) :
    scaleValue s + conj (scaleValue (1-s)) = 0 ↔
      scaleValue s - conj (scaleValue (1-s)) = 0 := by
  apply channel_zero_iff
  intro he
  rw [scale_reflection h hs hc, norm_mul, Complex.norm_conj] at he
  by_contra hn
  have hp := norm_pos_iff.mpr (show scaleValue (1-s) ≠ 0 by simpa using hn)
  nlinarith [mul_pos (sub_pos.mpr hb) hp]

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.shared_zero
#print axioms Theorem11.CenteredWave.image_odd
#print axioms Theorem11.CenteredWave.scale_gap
#print axioms Theorem11.CenteredWave.channel_zero_iff
