import FoldBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def halfGamma (s : ℂ) := Complex.Gamma (s/2) * Complex.Gamma (1-s/2)

theorem half_gamma (s : ℂ) : halfGamma s = (π:ℂ) / Complex.sin (π*s/2) := by
  rw [halfGamma, Complex.Gamma_mul_Gamma_one_sub, mul_div_assoc]

theorem half_balance (s : ℂ) :
    ‖halfGamma s‖ = ‖halfGamma (1-s)‖ ↔ foldGap s = 0 := by
  rw [half_gamma, half_gamma, show (π:ℂ)*(1-s)/2 = π/2-π*s/2 by ring,
    Complex.sin_pi_div_two_sub, norm_div, norm_div, div_eq_mul_inv (‖(π:ℂ)‖),
    div_eq_mul_inv (‖(π:ℂ)‖),
    mul_right_inj' (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)),
    inv_inj, foldGap, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => by
    nlinarith [norm_nonneg (Complex.sin (π*s/2)), norm_nonneg (Complex.cos (π*s/2))]⟩

theorem sine_vertical (s : ℂ) :
    (Complex.sin (π*s)).im = -foldGap s * Real.sinh (π*s.im) := by
  have he : (π:ℂ)*s = ((π*s.re:ℝ):ℂ) + ((π*s.im:ℝ):ℂ)*Complex.I := by
    push_cast
    linear_combination -(π:ℂ) * (Complex.re_add_im s)
  rw [fold_identity, show π*(s.re-1/2) = π*s.re-π/2 by ring,
    Real.sin_sub_pi_div_two, neg_neg, he, Complex.sin_add, Complex.cos_mul_I,
    Complex.sin_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, zero_mul, mul_zero, mul_one,
    zero_add, add_zero, sub_zero]

theorem gamma_real_iff {s : ℂ} (ht : s.im ≠ 0) :
    (Complex.Gamma s * Complex.Gamma (1-s)).im = 0 ↔ foldGap s = 0 := by
  have hn : Complex.sin (π*s) ≠ 0 := by
    intro h
    obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp h
    have hi := congrArg Complex.im hk
    norm_num [Complex.mul_im] at hi
    exact ht hi
  have hh := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero ht)
  rw [Complex.Gamma_mul_Gamma_one_sub, Complex.div_im, Complex.ofReal_im,
    Complex.ofReal_re, zero_mul, zero_div, zero_sub, neg_eq_zero, div_eq_zero_iff,
    or_iff_left (Complex.normSq_pos.mpr hn).ne', mul_eq_zero, or_iff_right Real.pi_ne_zero,
    sine_vertical, mul_eq_zero, or_iff_left hh, neg_eq_zero]

theorem gamma_residue_iff (i : Energy.ZeroPoint) (ht : i.val.im ≠ 0)
    {p q : ℂ} (hp : PairAt i.val p q) :
    (Complex.Gamma i.val * Complex.Gamma (1-i.val)).im = 0 ↔
      (q * conj p).im = 0 ∧ ‖q‖ ≤ ‖p‖ :=
  (gamma_real_iff ht).trans (fold_iff_both i hp)

/-- Closed form of the alternating tail Mellin integral in GammaLock.md. -/
def tailValue (s : ℂ) := halfGamma (1-s) * (1-eta (1-s))

theorem tail_at_zero {s : ℂ} (h : feRegular s) (hz : riemannZeta s = 0) :
    tailValue s = halfGamma (1-s) ∧ tailValue (1-s) = halfGamma s := by
  have hr := (fe_zero_obstruction h hz).1
  simp [tailValue, eta, hr, hz]

theorem tail_balance_iff {s : ℂ} (ht : s.im ≠ 0)
    (h : feRegular s) (hz : riemannZeta s = 0) :
    ‖tailValue s‖ = ‖tailValue (1-s)‖ ↔
    (Complex.Gamma s * Complex.Gamma (1-s)).im = 0 := by
  rw [(tail_at_zero h hz).1, (tail_at_zero h hz).2, eq_comm, half_balance,
    gamma_real_iff ht]

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.tail_balance_iff
#print axioms Theorem11.CenteredWave.half_balance
#print axioms Theorem11.CenteredWave.gamma_residue_iff
