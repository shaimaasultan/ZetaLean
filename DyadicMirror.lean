import GammaLock

noncomputable section
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def dyadicMirror (x y : ℂ) :=
  (y-x)*(1-2*x)*(1-2*y)/((1-x)*(1-y))

theorem mirror_phase (x y : ℂ) (hx : 2*x*conj y = 1) (hy : 2*y*conj x = 1) :
    dyadicMirror x y =
      (y-x)*(4*x*y)*conj ((1-x)*(1-y))/((1-x)*(1-y)) := by
  unfold dyadicMirror
  rw [map_mul, map_sub, map_sub, map_one]
  have a : 1-2*x = -2*x*(1-conj y) := by linear_combination -hx
  have b : 1-2*y = -2*y*(1-conj x) := by linear_combination -hy
  rw [a,b]
  ring

theorem mirror_size (x y : ℂ) (hx : 2*x*conj y = 1) (hy : 2*y*conj x = 1)
    (hw : (1-x)*(1-y) ≠ 0) : ‖dyadicMirror x y‖ = 2*‖y-x‖ := by
  have h := congrArg norm hx
  simp only [norm_mul, Complex.norm_conj, norm_one] at h
  have h4 : ‖(4:ℂ)*x*y‖ = 2 := by
    rw [norm_mul, norm_mul]
    norm_num at h ⊢
    linarith
  rw [mirror_phase x y hx hy, norm_div, norm_mul, Complex.norm_conj,
    norm_mul, h4, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hw), mul_comm]

theorem dyadic_filter (x y : ℂ) :
    (y-x)*(1-2*x)*(1-2*y) =
      2*(y-x)*(1-x)*(1-y)+(2*x*y-1)*(y-x) := by ring

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.mirror_phase
#print axioms Theorem11.CenteredWave.mirror_size
#print axioms Theorem11.CenteredWave.dyadic_filter
