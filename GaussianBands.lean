import AlternatingLock

/-! The analytic zero count and the real-kernel conjugation law are
supplied separately in GaussianBands.md. -/
noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

theorem gamma_from_horizontal_count {s : ℂ} (h : feRegular s)
    (hx : s.re ∈ Ioo (0:ℝ) 1) (ht : s.im ≠ 0) (hz : riemannZeta s = 0)
    (reality : scaleValue (conj (1-s)) = conj (scaleValue (1-s)))
    (unique : ∀ w : ℂ, w.re ∈ Ioo (0:ℝ) 1 → w.im = s.im →
      scaleValue w = 0 → w = s) :
    (Complex.Gamma s * Complex.Gamma (1-s)).im = 0 ∧
      ‖tailValue s‖ = ‖tailValue (1-s)‖ := by
  have hr : conj (1-s) = s := by
    apply unique
    · rw [Complex.conj_re, Complex.sub_re, Complex.one_re]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · simp
    · rw [reality, (both_vanish h hz).2, map_zero]
  have he := congrArg Complex.re hr
  rw [Complex.conj_re, Complex.sub_re, Complex.one_re] at he
  have hm : s.re = 1/2 := by linarith
  have hg := (gamma_real_iff ht).mpr ((gap_zero hx).mpr hm)
  exact ⟨hg,(tail_balance_iff ht h hz).mpr hg⟩

theorem moment_step {s : ℂ} {k : ℕ}
    (ha : (k:ℂ)+s/2 ≠ 0) (hb : (k:ℂ)-s/2 ≠ 0) :
    Complex.Gamma ((k:ℂ)+1+s/2) * Complex.Gamma ((k:ℂ)+1-s/2) =
      ((k:ℂ)^2-s^2/4) * (Complex.Gamma (k+s/2) * Complex.Gamma (k-s/2)) := by
  rw [show (k:ℂ)+1+s/2 = (k+s/2)+1 by ring,
    show (k:ℂ)+1-s/2 = (k-s/2)+1 by ring,
    Complex.Gamma_add_one _ ha, Complex.Gamma_add_one _ hb]
  ring

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.gamma_from_horizontal_count
#print axioms Theorem11.CenteredWave.moment_step
