import ShiftTest
import Mathlib.NumberTheory.VonMangoldt

noncomputable section
open Real
namespace Theorem11.CenteredWave

def elementaryPart (w : ℂ) := ((2:ℂ)^w - 1)*halfGamma w
def halfMultiplier (w : ℂ) := scaleValue (1/2-w) / elementaryPart w

theorem reflected_factor (w : ℂ) :
    scaleValue (1-w) = elementaryPart w * eta w := by
  rw [scaleValue, sub_sub_cancel, elementaryPart]

theorem elementary_ne_zero {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1) :
    elementaryPart w ≠ 0 := by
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
  rw [elementaryPart, half_gamma]
  exact mul_ne_zero (sub_ne_zero.mpr (two_ne_one (by linarith)))
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hs)

theorem averaged_transfer {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1) (g : ℂ) :
    halfMultiplier w * (scaleValue (1-w)*g) =
    eta w * (scaleValue (1/2-w)*g) := by
  have hn := elementary_ne_zero hl hr
  rw [halfMultiplier, reflected_factor]
  field_simp

theorem dyadic_residue {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1)
    {m : ℂ} (hm : m ≠ 0) :
    m * scaleValue (1/2-w) * (1-(2:ℂ)^(1-w)) ≠ 0 := by
  have hn : (1-w).re ≠ 0 := by simp; linarith
  exact mul_ne_zero (mul_ne_zero hm (both_shifts hl hr).1)
    (sub_ne_zero.mpr (two_ne_one hn).symm)

open scoped ArithmeticFunction

/-- After removing dyadic zeros the inverse multiplier needs 1/zeta. -/
theorem transfer_off_zeros {w : ℂ} (hn : elementaryPart w ≠ 0)
    (hz : riemannZeta w ≠ 0) (g : ℂ) :
    (halfMultiplier w / riemannZeta w) * (scaleValue (1-w)*g) =
      (1-(2:ℂ)^(1-w)) * (scaleValue (1/2-w)*g) := by
  rw [halfMultiplier, reflected_factor, eta]
  field_simp

/-- A lower bound to the right of one survives a horizontal move
when its fourth power exceeds that of the error budget. -/
theorem horizontal_move {z y : ℂ} {a : ℝ}
    (hz : (2*a)^4 ≤ ‖z‖^4) (he : ‖z-y‖ ≤ a) : a ≤ ‖y‖ := by
  have hh : 2*a ≤ ‖z‖ := by
    by_contra! h
    exact (not_lt.mpr hz) (pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (4:ℕ) ≠ 0))
  linarith [norm_le_norm_sub_add z y]

theorem collapse_and_recover :
    ArithmeticFunction.vonMangoldt * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
      = ArithmeticFunction.log ∧
    ArithmeticFunction.log * (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
      = ArithmeticFunction.vonMangoldt :=
  ⟨ArithmeticFunction.vonMangoldt_mul_zeta,
    ArithmeticFunction.log_mul_moebius_eq_vonMangoldt⟩

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.averaged_transfer
#print axioms Theorem11.CenteredWave.dyadic_residue
#print axioms Theorem11.CenteredWave.collapse_and_recover
#print axioms Theorem11.CenteredWave.transfer_off_zeros
#print axioms Theorem11.CenteredWave.horizontal_move
