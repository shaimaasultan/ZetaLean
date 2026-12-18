import TwoResidues
import Mathlib.Analysis.Real.Pi.Bounds

/-! Link the sine/cosine fold (All Results, p. 10) and the horizontal
well (p. 5) to the two individual residues. No global well sign is assumed
in the identities. The last theorem takes that sign as an explicit premise. -/
noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Theorem11.CenteredWave

def foldGap (w : ℂ) : ℝ :=
  ‖Complex.sin ((π:ℂ)*w/2)‖^2 - ‖Complex.cos ((π:ℂ)*w/2)‖^2

theorem fold_identity (w : ℂ) :
    foldGap w = Real.sin (π*(w.re-1/2)) := by
  let v := (π:ℂ)*w/2
  have he : v + conj v = ((π * w.re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
    congr 1
    unfold v
    simp
    ring
  rw [show π*(w.re-1/2) = π*w.re - π/2 by ring, Real.sin_sub_pi_div_two]
  apply Complex.ofReal_injective
  rw [foldGap, Complex.ofReal_sub, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.mul_conj,
    Complex.ofReal_neg, Complex.ofReal_cos, ← he, Complex.cos_add,
    Complex.sin_conj, Complex.cos_conj]
  unfold v
  ring

theorem gap_zero {w : ℂ} (hx : w.re ∈ Ioo (0:ℝ) 1) :
    foldGap w = 0 ↔ w.re = 1/2 := by
  have hu : -π < π*(w.re-1/2) := by nlinarith [hx.1, Real.pi_pos]
  have hv : π*(w.re-1/2) < π := by nlinarith [hx.2, Real.pi_pos]
  rw [fold_identity, Real.sin_eq_zero_iff_of_lt_of_lt hu hv, mul_eq_zero,
    or_iff_right Real.pi_ne_zero, sub_eq_zero]

theorem gap_bound (w : ℂ) : |foldGap w| ≤ |displacement w| := by
  rw [fold_identity, displacement, Real.abs_sinh]
  refine Real.abs_sin_le_abs.trans (le_trans ?_ (Real.self_le_sinh_iff.mpr (abs_nonneg _)))
  rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_d2]) (abs_nonneg _)

theorem fold_residue_gap (i : Energy.ZeroPoint) {p q : ℂ} (h : PairAt i.val p q) :
    ‖p‖^2 * foldGap i.val ^ 2 / 2 ≤
      max |(q * conj p).im| (‖q‖^2 - ‖p‖^2) := by
  have hw := strip_zero_xi (Energy.strip i).1 i.property.1 i.property.2.2
  have hb := sq_le_sq.mpr (gap_bound i.val)
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (sq_nonneg ‖p‖)) (by norm_num : (0:ℝ) ≤ 2))
  exact le_max_iff.mpr (off_line_gap hw h)

theorem fold_iff_both (i : Energy.ZeroPoint) {p q : ℂ} (h : PairAt i.val p q) :
    foldGap i.val = 0 ↔ (q * conj p).im = 0 ∧ ‖q‖ ≤ ‖p‖ := by
  have hw := strip_zero_xi (Energy.strip i).1 i.property.1 i.property.2.2
  exact (gap_zero (Energy.strip i)).trans (two_tests hw h).symm

/-- Only the right half of the open strip is needed. -/
theorem right_well_suffices
    (hs : ∀ x t : ℝ, 1/2 < x → x < 1 → 0 < deriv (well t) x) :
    ∀ i : Energy.ZeroPoint, ∀ p q : ℂ, PairAt i.val p q →
      (q * conj p).im = 0 ∧ ‖q‖ ≤ ‖p‖ := by
  have hup (i : Energy.ZeroPoint) : i.val.re ≤ 1/2 := by
    by_contra! h
    have hh := hs _ i.val.im h (Energy.strip i).2
    rw [stationary_at_zero i.property.1] at hh
    exact (lt_irrefl _ hh)
  intro i p q h
  apply (fold_iff_both i h).mp
  apply (gap_zero (Energy.strip i)).mpr
  obtain ⟨j,hj⟩ := Energy.reflect_point Energy.strip i
  have hl := hup j
  rw [hj,Complex.sub_re,Complex.one_re] at hl
  linarith [hup i]

/-- Horizontal log slope of a reflected pair at the same ordinate. -/
theorem pair_slope (v d y : ℝ) (hm : 0 < (v-d)^2+y^2) (hp : 0 < (v+d)^2+y^2) :
    (v-d)/((v-d)^2+y^2)+(v+d)/((v+d)^2+y^2) =
    2*v*(v^2+y^2-d^2)/(((v-d)^2+y^2)*((v+d)^2+y^2)) := by
  field_simp
  ring

theorem negative_inside_disk {v d y : ℝ} (hv : 0 < v)
    (hm : 0 < (v-d)^2+y^2) (hp : 0 < (v+d)^2+y^2) :
    (v-d)/((v-d)^2+y^2)+(v+d)/((v+d)^2+y^2) < 0 ↔ v^2+y^2 < d^2 := by
  rw [pair_slope v d y hm hp, div_lt_iff₀ (mul_pos hm hp), zero_mul]
  have h : 0 < 2*v := by positivity
  have e : 2*v*(v^2+y^2-d^2) < 2*v*0 ↔ v^2+y^2-d^2 < 0 :=
    mul_lt_mul_iff_right₀ h
  simpa only [mul_zero, sub_neg] using e

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.negative_inside_disk
#print axioms Theorem11.CenteredWave.fold_identity
#print axioms Theorem11.CenteredWave.gap_zero
#print axioms Theorem11.CenteredWave.fold_residue_gap
#print axioms Theorem11.CenteredWave.fold_iff_both
#print axioms Theorem11.CenteredWave.right_well_suffices
