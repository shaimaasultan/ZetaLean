import CenteredWave
import AnalyticInputs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Test the centered wave before summing over zeros.
The two positions are x = 1/2 and x = 1/2 + 4 on the paper's fixed grid.
The final theorem is an equivalence. It does not assert the required interval bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Theorem11.CenteredWave
open CotPhase

def inSegment (v : ℂ) : Prop := ∃ r : ℝ, r ∈ Icc (-1) 1 ∧ v = (r : ℂ)

theorem first_node_iff (w : ℂ) : inSegment (stand w 4) ↔ w.re = 1/2 := by
  constructor
  · rintro ⟨r,hr,he⟩
    have hc : Complex.cos (((w-1/2)*4)*Complex.I) = Complex.cos (Real.arccos r) := by
      rw [Complex.cos_mul_I, ← Complex.ofReal_cos, Real.cos_arccos hr.1 hr.2]
      exact he
    obtain ⟨k,hk⟩ := Complex.cos_eq_cos_iff.mp hc
    rcases hk with hk | hk <;>
      have hi := congrArg Complex.im hk <;>
      norm_num [Complex.mul_im, Complex.mul_re] at hi <;> linarith
  · intro hw
    have he : w = line w.im := by
      apply Complex.ext
      · rw [line_re, hw]
      · rw [line_im]
    exact ⟨Real.cos (w.im*4), ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩,
      (congrArg (fun s => stand s 4) he).trans (oscillation w.im 4)⟩

/-- The residue at the first positive node is a real multiple in [-1,1]
of the nonzero midpoint residue of the same pole. -/
def residueLock (w : ℂ) : Prop :=
  ∃ p q : ℂ, p ≠ 0 ∧ ResidueLimit (density (π/2) 0) w p ∧
    ResidueLimit (density (π/2) 4) w q ∧ inSegment (q/p)

theorem residue_pair {w : ℂ} (hw : entireXi w = 0) :
    ∃ p : ℂ, p ≠ 0 ∧ ResidueLimit (density (π/2) 0) w p ∧
      ResidueLimit (density (π/2) 4) w (p * stand w 4) := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hw
  have hc : ContinuousAt (W (π/2)) w := by unfold W; fun_prop
  have hf (u : ℝ) : ContinuousAt (fun s => stand s u) w := by unfold stand; fun_prop
  have hn : W (π/2) w ≠ 0 := mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)
  refine ⟨(m:ℂ)*W (π/2) w, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hn, ?_,
    (hl.times hc).times (hf 4)⟩
  have h : ResidueLimit (density (π/2) 0) w ((m:ℂ)*W (π/2) w * stand w 0) :=
    (hl.times hc).times (hf 0)
  simpa only [show stand w 0 = 1 by simp [stand], mul_one] using h

theorem residue_lock_iff {w : ℂ} (hw : entireXi w = 0) :
    residueLock w ↔ w.re = 1/2 := by
  obtain ⟨p,hp,h0,h4⟩ := residue_pair hw
  rw [← first_node_iff]
  constructor
  · rintro ⟨u,v,_,hu,hv,h⟩
    have he : u = p := tendsto_nhds_unique hu h0
    have hf : v = p * stand w 4 := tendsto_nhds_unique hv h4
    rwa [he,hf,mul_div_cancel_left₀ _ hp] at h
  · intro h
    exact ⟨p,_,hp,h0,h4,by rwa [mul_div_cancel_left₀ _ hp]⟩

theorem rh_iff_residue_lock :
    RiemannHypothesis ↔ ∀ i : Energy.ZeroPoint, residueLock i.val := by
  have hx (i : Energy.ZeroPoint) : entireXi i.val = 0 :=
    strip_zero_xi (Energy.strip i).1 i.property.1 i.property.2.2
  constructor
  · intro rh i
    exact (residue_lock_iff (hx i)).mpr (rh _ i.property.1 i.property.2.1 i.property.2.2)
  · intro h w hz hn h1
    let i : Energy.ZeroPoint := ⟨w,hz,hn,h1⟩
    exact (residue_lock_iff (hx i)).mp (h i)

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.first_node_iff
#print axioms Theorem11.CenteredWave.residue_pair
#print axioms Theorem11.CenteredWave.residue_lock_iff
#print axioms Theorem11.CenteredWave.rh_iff_residue_lock
