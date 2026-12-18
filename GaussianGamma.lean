import GammaLock

/-! Pointwise Gaussian mirror identities and the gamma factors of the
fourth angular moment. The Mellin integration is in GaussianGamma.md. -/
noncomputable section
open Real
namespace Theorem11.CenteredWave

def angularDefect (a b : ℝ) := 8*a^2*b^2 / (a^2+b^2)^2

theorem defect_mirrors (a b : ℝ) :
    angularDefect a (-b) = angularDefect a b ∧
    angularDefect (-a) b = angularDefect a b ∧
    angularDefect b a = angularDefect a b ∧
    angularDefect (-b) (-a) = angularDefect a b := by
  unfold angularDefect
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem polar_angles {a b r θ : ℝ} (hr : r ≠ 0) (ha : a = r*Real.cos θ)
    (hb : b = r*Real.sin θ) :
    Real.sin (π*(2*θ/π)) = 2*a*b/(a^2+b^2) ∧
    Real.cos (π*(2*θ/π)) = (a^2-b^2)/(a^2+b^2) := by
  have h : a^2+b^2 = r^2 := by
    rw [ha,hb,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one]
  rw [h, ha, hb, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_two_mul, Real.cos_two_mul]
  constructor
  · field_simp
  · field_simp
    linarith [Real.cos_sq_add_sin_sq θ]

theorem gaussian_gamma {a b u : ℝ}
    (hs : Real.sin (π*u) = 2*a*b/(a^2+b^2)) :
    Real.Gamma u * Real.Gamma (1-u) = π*(a^2+b^2)/(2*a*b) := by
  rw [Real.Gamma_mul_Gamma_one_sub, hs, div_div_eq_mul_div]

theorem gaussian_cot {a b u : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : Real.sin (π*u) = 2*a*b/(a^2+b^2))
    (hc : Real.cos (π*u) = (a^2-b^2)/(a^2+b^2)) :
    Real.cot (π*u)*Real.cot (π*(1-u)) = -((a^2-b^2)/(2*a*b))^2 := by
  have hn : 0 < a^2+b^2 := by positivity
  rw [show π*(1-u) = π-π*u by ring, Real.cot_eq_cos_div_sin,
    Real.cot_eq_cos_div_sin, Real.sin_pi_sub, Real.cos_pi_sub, hs, hc]
  field_simp

theorem defect_gamma {a b u : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hs : Real.sin (π*u) = 2*a*b/(a^2+b^2)) :
    angularDefect a b * (Real.Gamma u * Real.Gamma (1-u))^2 = 2*π^2 := by
  have hn : 0 < a^2+b^2 := by positivity
  rw [gaussian_gamma hs, angularDefect]
  field_simp
  ring

theorem defect_cell {n x : ℝ} (hn : 0 < n) :
    angularDefect n x = 2*x*(2*x/(x^2+n^2)+x*(2*(n^2-x^2)/(x^2+n^2)^2)) := by
  have hp : 0 < x^2+n^2 := by positivity
  rw [angularDefect, add_comm (n^2)]
  field_simp
  ring

def angleMoment (s : ℂ) := 4 * Complex.Gamma (1+s/2)*Complex.Gamma (1-s/2)

theorem angle_moment_gamma {s : ℂ} (hs : s ≠ 0) :
    angleMoment s = 2*s*halfGamma s := by
  rw [angleMoment, add_comm (1:ℂ), Complex.Gamma_add_one _ (by exact div_ne_zero hs (by norm_num)),
    halfGamma]
  ring

theorem double_moment {s : ℂ} (hs : s ≠ 0) :
    angleMoment (2*s) = 4*s*(Complex.Gamma s * Complex.Gamma (1-s)) := by
  rw [angle_moment_gamma (mul_ne_zero (by norm_num) hs), halfGamma,
    show 2*s/2 = s by ring]
  ring

theorem angle_tail {s : ℂ} (h : feRegular s) (hz : riemannZeta s = 0)
    (hs : s ≠ 0) :
    angleMoment (1-s) = 2*(1-s)*tailValue s ∧
    angleMoment s = 2*s*tailValue (1-s) := by
  rw [angle_moment_gamma (sub_ne_zero.mpr h.2.symm), angle_moment_gamma hs,
    (tail_at_zero h hz).1, (tail_at_zero h hz).2]
  exact ⟨rfl,rfl⟩

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.defect_mirrors
#print axioms Theorem11.CenteredWave.polar_angles
#print axioms Theorem11.CenteredWave.double_moment
#print axioms Theorem11.CenteredWave.gaussian_cot
#print axioms Theorem11.CenteredWave.defect_gamma
#print axioms Theorem11.CenteredWave.defect_cell
#print axioms Theorem11.CenteredWave.angle_tail
