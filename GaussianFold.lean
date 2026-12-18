import ShiftTest

/-! Fourth angular projection of the two Gaussian unit orbits.
The analytic convergence estimates are written in GaussianFold.md. -/
noncomputable section
open Real
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

theorem unit_orbit (z : ℂ) :
    z + Complex.I*z + (-z) + (-(Complex.I*z)) = 0 ∧
    z^4 + (Complex.I*z)^4 + (-z)^4 + (-(Complex.I*z))^4 = 4*z^4 := by
  have hi : Complex.I^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by rfl, pow_mul, Complex.I_sq]
    norm_num
  constructor
  · ring
  · rw [show (-(Complex.I*z))^4 = (Complex.I*z)^4 by ring, mul_pow, hi]
    ring

def fourth (x : ℝ) : ℂ := ((x:ℂ)+Complex.I)^4 / (((x:ℂ)^2+1)^2)
def cell (x : ℝ) : ℝ := 2*x/(x^2+1)

theorem fourth_real (x : ℝ) : (fourth x).re = 1 - 2*cell x^2 := by
  have he : ((x:ℂ)^2+1)^2 = (((x^2+1)^2:ℝ):ℂ) := by push_cast; rfl
  rw [fourth, he, Complex.div_ofReal_re, show (4:ℕ) = 2*2 by rfl, pow_mul]
  simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.add_re,
    Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
  unfold cell
  have hd : 0 < x^2+1 := by positivity
  field_simp
  ring

theorem fourth_error {x : ℝ} (hx : 0 < x) :
    0 ≤ 1 - (fourth x).re ∧ 1 - (fourth x).re ≤ 8/x^2 := by
  rw [fourth_real, sub_sub_cancel]
  constructor
  · positivity
  · unfold cell
    have hd : 0 < x^2+1 := by positivity
    field_simp
    nlinarith [sq_nonneg x]

theorem fourth_factors {ι : Type*} (S : Finset ι) (a : ι → ℂ) (x : ℝ)
    (h : (x:ℂ)+Complex.I = ∏ i ∈ S, a i)
    (hn : (x:ℂ)^2+1 = ∏ i ∈ S, (a i * conj (a i))) :
    fourth x = ∏ i ∈ S, ((a i)^4 / (a i * conj (a i))^2) := by
  rw [fourth, h, hn, Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_pow]

theorem alternating_cell {n : ℝ} (hn : 0 < n) :
    1 - (fourth n).re =
      2*(2/(1+n^2) + 2*(n^2-1)/(1+n^2)^2) := by
  rw [fourth_real, sub_sub_cancel, cell, add_comm (1:ℝ) (n^2)]
  have hd : 0 < n^2+1 := by positivity
  field_simp
  ring

theorem log_radius {n : ℝ} (hn : 0 < n) :
    0 ≤ Real.log (n^2+1)/2 - Real.log n ∧
    Real.log (n^2+1)/2 - Real.log n ≤ 1/(2*n^2) := by
  have he : Real.log (n^2+1)/2 - Real.log n = Real.log (1+1/n^2)/2 := by
    rw [show 1+1/n^2 = (n^2+1)/n^2 by field_simp,
      Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [he]
  have h : 1 ≤ 1+1/n^2 := by simp; positivity
  constructor
  · exact div_nonneg (Real.log_nonneg h) (by norm_num)
  · have hu := Real.log_le_sub_one_of_pos (show 0 < 1+1/n^2 by positivity)
    rw [show 1/(2*n^2) = 1/n^2/2 by ring]
    linarith

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.log_radius
#print axioms Theorem11.CenteredWave.alternating_cell
#print axioms Theorem11.CenteredWave.unit_orbit
#print axioms Theorem11.CenteredWave.fourth_factors
#print axioms Theorem11.CenteredWave.fourth_error
