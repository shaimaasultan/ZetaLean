import ShiftTest

noncomputable section
open Real
namespace Theorem11.CenteredWave

theorem mirror_angle (u : ℝ) :
    2 * Real.sin (2*((π-u)/4))^2 = 1 + Real.cos u := by
  rw [show 2*((π-u)/4) = (π-u)/2 by ring]
  have h := Real.cos_two_mul' ((π-u)/2)
  rw [show 2*((π-u)/2) = π-u by ring, Real.cos_pi_sub] at h
  linarith [Real.sin_sq_add_cos_sq ((π-u)/2)]

private theorem cos_step (n u : ℝ) :
    Real.cos ((n+1)*u) = 2*Real.cos u*Real.cos (n*u) - Real.cos ((n-1)*u) := by
  rw [add_mul, sub_mul, one_mul, Real.cos_add, Real.cos_sub]
  ring

theorem mirror_fifth (u : ℝ) :
    126 + 210*Real.cos u + 120*Real.cos (2*u) + 45*Real.cos (3*u)
      + 10*Real.cos (4*u) + Real.cos (5*u) =
    16*(2*Real.sin (2*((π-u)/4))^2)^5 := by
  have h3 := cos_step 2 u
  have h4 := cos_step 3 u
  have h5 := cos_step 4 u
  norm_num at h3 h4 h5
  rw [mirror_angle, h5, h4, h3, Real.cos_two_mul]
  ring

/-- The scalar contradiction after retaining both horizontal zero contributions. -/
theorem strip_contradiction {L h d A B C D E F : ℝ}
    (hl : 1 ≤ L) (hh : h = 1/(5*L)) (hd : 0 < d) (hw : d ≤ h + 1/(19*L))
    (hp : 0 ≤ 126*A + 210*B + 120*C + 45*D + 10*E + F)
    (ha : A ≤ 5*L + h) (hb : B ≤ L/2 - 1/d - 1/2)
    (hc : C ≤ L/2) (he : D ≤ L/2) (hf : E ≤ L/2) (hg : F ≤ L/2) : False := by
  have hlp : 0 < L := by linarith
  have hu : h ≤ 1/5 := by
    rw [hh]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi : 95*L/24 ≤ 1/d := by
    apply le_trans _ (one_div_le_one_div_of_le hd hw)
    rw [hh]
    field_simp
    linarith
  linarith

theorem shift_ratio_test {w : ℂ} (hl : 1/2 < w.re) (hr : w.re < 1) :
    clean w / scaleValue (1/2-w) = 0 ↔ riemannZeta w = 0 := by
  rw [div_eq_zero_iff, or_iff_left (both_shifts hl hr).1,
    clean_zero_iff (by linarith) (by linarith)]

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.mirror_angle
#print axioms Theorem11.CenteredWave.mirror_fifth
#print axioms Theorem11.CenteredWave.strip_contradiction
#print axioms Theorem11.CenteredWave.shift_ratio_test
