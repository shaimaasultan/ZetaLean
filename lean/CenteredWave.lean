import CotangentPhase
import Mathlib.MeasureTheory.Group.Integral

/-! Centered traveling and standing waves on the actual xi contour.
The analytic convergence and contour shift are proved in CenteredWave.md.
The identities between whole integrals below are pointwise changes of
integrand or measure-preserving substitutions, valid even before convergence. -/
noncomputable section
open Real MeasureTheory
namespace Theorem11.CenteredWave
open CotPhase

def travel (s : ℂ) (u : ℝ) := Complex.exp ((s-1/2)*u)
def stand (s : ℂ) (u : ℝ) := Complex.cosh ((s-1/2)*u)

theorem balanced (s : ℂ) (u : ℝ) :
    stand s u = (travel s u + travel s (-u))/2 := by
  simp [stand, Complex.cosh, travel]

theorem traveling_size (s : ℂ) (u : ℝ) :
    ‖travel s u‖ = ‖travel s (-u)‖ ↔ s.re = 1/2 ∨ u = 0 := by
  unfold travel
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp]
  simp only [Complex.ofReal_neg, mul_neg, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hs : (s-1/2).re = s.re-1/2 := by norm_num
  rw [hs, ← sub_eq_zero (a := s.re) (b := 1/2), ← mul_eq_zero]
  constructor <;> intro h <;> linarith

theorem oscillation (t u : ℝ) : stand (line t) u = (Real.cos (t*u) : ℂ) := by
  unfold stand line
  rw [show ((1/2+(t:ℂ)*Complex.I)-1/2)*u = ((t:ℂ)*u)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.ofReal_cos, Complex.ofReal_mul]

theorem spatial (s : ℂ) (u : ℝ) : stand s (-u) = stand s u := by
  rw [stand, stand, Complex.ofReal_neg, mul_neg, Complex.cosh_neg]

theorem spectral (s : ℂ) (u : ℝ) : stand (1-s) u = stand s u := by
  rw [stand, stand, show 1-s-1/2 = -(s-1/2) by ring, neg_mul, Complex.cosh_neg]

def density (b u : ℝ) (s : ℂ) := xiSlope s * W b s * stand s u
def vertical (c t : ℝ) : ℂ := c + (t:ℂ)*Complex.I
def contour (b c u : ℝ) : ℂ :=
  (2*(π:ℂ))⁻¹ * ∫ t : ℝ, density b u (vertical c t)

theorem contour_even (b c u : ℝ) : contour b c (-u) = contour b c u := by
  simp only [contour, density, spatial]

theorem lattice_lock (n : ℤ) :
    contour (π/2) (-1/6) (4*n) = contour (π/2) (-1/6) (-(4*n)) :=
  (contour_even _ _ _).symm

theorem opposite_lines (b c u : ℝ) : contour b (1-c) u = -contour b c u := by
  have he (t : ℝ) : density b u (vertical (1-c) t) = -density b u (vertical c (-t)) := by
    rw [show vertical (1-c) t = 1-vertical c (-t) by unfold vertical; push_cast; ring]
    rw [density, density, xiSlope_reflect, (reflected b _).1, spectral, neg_mul, neg_mul]
  unfold contour
  have hn : (∫ t : ℝ, density b u (vertical c (-t))) =
      ∫ t : ℝ, density b u (vertical c t) :=
    integral_neg_eq_self (fun t : ℝ => density b u (vertical c t)) volume
  simp only [he, integral_neg, hn, mul_neg]

theorem half_residues (b c u : ℝ) (Z : ℂ)
    (hshift : contour b (1-c) u - contour b c u = Z) :
    contour b c u = -Z/2 := by
  rw [opposite_lines] at hshift
  rw [← hshift]
  ring

theorem mode (b u : ℝ) {w : ℂ} (hw : entireXi w = 0) :
    ∃ m : ℕ, 0 < m ∧ ResidueLimit (density b u) w (m * W b w * stand w u) := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hw
  have hc : ContinuousAt (W b) w := by unfold W; fun_prop
  have hf : ContinuousAt (fun s => stand s u) w := by unfold stand; fun_prop
  exact ⟨m,hm,(hl.times hc).times hf⟩

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.balanced
#print axioms Theorem11.CenteredWave.traveling_size
#print axioms Theorem11.CenteredWave.oscillation
#print axioms Theorem11.CenteredWave.lattice_lock
#print axioms Theorem11.CenteredWave.opposite_lines
#print axioms Theorem11.CenteredWave.half_residues
#print axioms Theorem11.CenteredWave.mode
