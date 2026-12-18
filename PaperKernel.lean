import ZetaLean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Cotangent locks and the journal's spectral quotient (pp. 22, 25, 35, 44). -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Theorem11.Paper

def lock (A B : ℝ) := A*B + 2*A - √(A*B) - A*(A+1)

theorem lock_factor {A B : ℝ} (hp : 0 ≤ A*B) :
    lock A B = (√(A*B)-A)*(√(A*B)+A-1) := by
  unfold lock
  nlinarith [Real.sq_sqrt hp]

theorem paired_algebra {A B : ℝ} (hp : 0 < A*B)
    (h : lock A B = 0) (k : lock B A = 0) : A = B := by
  have hs := Real.sq_sqrt hp.le
  rw [lock_factor hp.le, mul_eq_zero] at h
  rw [lock_factor (by rw [mul_comm]; exact hp.le), mul_comm B A, mul_eq_zero] at k
  rcases h with h | h
  · rw [sub_eq_zero.mp h, sq] at hs
    exact mul_left_cancel₀ (left_ne_zero_of_mul hp.ne') hs
  rcases k with k | k
  · rw [sub_eq_zero.mp k, sq] at hs
    exact mul_right_cancel₀ (right_ne_zero_of_mul hp.ne') hs.symm
  linarith

theorem paired_lock {a x : ℝ} (ha : a ∈ Ioo 0 π) (hx : x ∈ Ioo 0 1)
    (hp : 0 < factor a x * factor a (1-x)) :
    phi a x = 0 ∧ phi a (1-x) = 0 ↔ x = 1/2 := by
  constructor
  · rintro ⟨h,k⟩
    change lock (factor a (1-x)) (factor a (1-(1-x))) = 0 at k
    rw [sub_sub_cancel] at k
    have he := paired_algebra hp h k
    have hs {y : ℝ} (hy : y ∈ Ioo 0 1) : 0 < Real.sin (a*y) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha.1 hy.1)
        ((mul_lt_of_lt_one_right ha.1 hy.2).trans ha.2)
    have ht := hs (show 1-x ∈ Ioo (0:ℝ) 1 from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    unfold factor at he
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, inv_div, inv_div,
      div_eq_div_iff (hs hx).ne' ht.ne'] at he
    apply (reflected_lock ha hx).mp
    rw [reflected_eval, show a*(2*x-1) = a*x-a*(1-x) by ring, Real.sin_sub]
    linarith
  · rintro rfl
    have hm : (1:ℝ)-1/2 = 1/2 := by norm_num
    have hpos : 0 < factor a (1/2) :=
      inv_pos.mpr (Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith [ha.1]) (by linarith [ha.2]))
    simp only [hm, and_self, phi, Real.sqrt_mul_self hpos.le]
    ring

theorem extra_root : lock (1/3) (4/3) = 0 ∧ lock (4/3) (1/3) ≠ 0 := by
  have he : √((1:ℝ)/3*(4/3)) = 2/3 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  unfold lock
  rw [mul_comm ((4:ℝ)/3) (1/3), he]
  norm_num

theorem quotient_obstruction {A : ℝ → ℂ} (hA : Continuous A)
    {K : ℂ → ℂ} {w : ℂ} (hw : entireXi w = 0)
    (hk : ∀ᶠ z in 𝓝[≠] w, K z = windowFourier A z / xiSlope z)
    (hc : ContinuousAt K w) (x : ℂ) :
    K w = 0 ∧ ResidueLimit (fun z => xiSlope z * K z * Complex.exp (Complex.I*z*x)) w 0 ∧
    (K w = windowFourier A w ↔ windowFourier A w = 0) := by
  obtain ⟨_,_,h0,_⟩ := window_ratio_at_zero hA hw hk hc
  exact ⟨h0, window_mode_residue hA hw hk hc x, by rw [h0, eq_comm]⟩

theorem single_lock_counterexample :
    ∃ a x : ℝ, a ∈ Ioo 0 π ∧ x ∈ Ioo 0 1 ∧ x ≠ 1/2 ∧
      phi a x = 0 ∧ phi a (1-x) ≠ 0 := by
  let u := Real.arctan 3
  let v := Real.arctan (3/4)
  have hu : 0 < u := Real.arctan_pos.mpr (by norm_num)
  have hv : 0 < v := Real.arctan_pos.mpr (by norm_num)
  have ha : 0 < u+v := add_pos hu hv
  have hb : u+v < π := by
    unfold u v
    linarith [Real.arctan_lt_pi_div_two 3, Real.arctan_lt_pi_div_two (3/4)]
  let x := u/(u+v)
  have hx : x ∈ Ioo (0:ℝ) 1 := ⟨div_pos hu ha, (div_lt_one ha).mpr (by linarith)⟩
  have he : (u+v)*x = u := mul_div_cancel₀ _ ha.ne'
  have hf : (u+v)*(1-x) = v := by rw [mul_sub, he]; ring
  have hA : factor (u+v) x = 1/3 := by
    rw [factor, he, show u = Real.arctan 3 from rfl, Real.tan_arctan]; norm_num
  have hB : factor (u+v) (1-x) = 4/3 := by
    rw [factor, hf, show v = Real.arctan (3/4) from rfl, Real.tan_arctan]; norm_num
  refine ⟨u+v,x,⟨ha,hb⟩,hx,?_,?_,?_⟩
  · intro h
    rw [show 1-x = x by linarith, hA] at hB
    norm_num at hB
  · change lock (factor (u+v) x) (factor (u+v) (1-x)) = 0
    rw [hA,hB]; exact extra_root.1
  · change lock (factor (u+v) (1-x)) (factor (u+v) (1-(1-x))) ≠ 0
    rw [sub_sub_cancel,hB,hA]; exact extra_root.2

/-- A revised normalization of the cotangent pair. The sine factors remove its poles. -/
def core (a : ℝ) (s : ℂ) :=
  Complex.cos (a*s) * Complex.cos (a*(1-s)) * Complex.exp (-((s-1/2)^4))

def companion (a : ℝ) (s : ℂ) := (s-1/2) * core a s

theorem cot_normalized (a : ℝ) (s : ℂ)
    (h : Complex.sin (a*s) ≠ 0) (k : Complex.sin (a*(1-s)) ≠ 0) :
    (Complex.cos (a*s)/Complex.sin (a*s)) *
      (Complex.cos (a*(1-s))/Complex.sin (a*(1-s))) *
      (Complex.sin (a*s)*Complex.sin (a*(1-s))*Complex.exp (-((s-1/2)^4))) = core a s := by
  unfold core
  field_simp

theorem reflection (a : ℝ) (s : ℂ) :
    core a (1-s) = core a s ∧ companion a (1-s) = -companion a s := by
  have h : core a (1-s) = core a s := by
    unfold core
    rw [sub_sub_cancel, show (1-s-1/2)^4 = (s-1/2)^4 by ring, mul_comm (Complex.cos _)]
  refine ⟨h, ?_⟩
  rw [companion, h, companion]; ring

lemma cos_nonreal {z : ℂ} (h : z.im ≠ 0) : Complex.cos z ≠ 0 := by
  intro hz
  obtain ⟨k,rfl⟩ := Complex.cos_eq_zero_iff.mp hz
  apply h
  rw [div_eq_mul_inv]
  norm_num [Complex.mul_im]

theorem companion_ne {a : ℝ} (ha : 0 < a) {w : ℂ} (hi : w.im ≠ 0) :
    companion a w ≠ 0 := by
  have hw : w-1/2 ≠ 0 := by
    intro h
    apply hi
    rw [sub_eq_zero.mp h]; norm_num
  unfold companion core
  refine mul_ne_zero hw (mul_ne_zero (mul_ne_zero (cos_nonreal ?_) (cos_nonreal ?_))
    (Complex.exp_ne_zero _))
  · simpa [Complex.mul_im] using mul_ne_zero ha.ne' hi
  · simp [Complex.mul_im, ha.ne', hi]

theorem nonzero_mode {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : entireXi w = 0)
    (hi : w.im ≠ 0) (x : ℂ) :
    ∃ m : ℕ, 0 < m ∧
      ResidueLimit (fun z => xiSlope z * companion a z * Complex.exp (Complex.I*z*x))
        w (m * companion a w * Complex.exp (Complex.I*w*x)) ∧
      (m : ℂ) * companion a w * Complex.exp (Complex.I*w*x) ≠ 0 := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hw
  have hc : ContinuousAt (companion a) w := by unfold companion core; fun_prop
  have he : ContinuousAt (fun z => Complex.exp (Complex.I*z*x)) w := by fun_prop
  exact ⟨m,hm,(hl.times hc).times he,mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (companion_ne ha hi)) (Complex.exp_ne_zero _)⟩

/-- The interpolation multiplier is even. It preserves every nonreal mode. -/
def adjusted (a : ℝ) (g : ℂ → ℂ) (s : ℂ) :=
  core a s * (-(1/2) * Complex.cos (a*s) * Complex.cos (a*(1-s)) * Complex.exp (g s))

theorem adjusted_reflection (a : ℝ) {g : ℂ → ℂ} (h : ∀ s, g (1-s) = g s) (s : ℂ) :
    adjusted a g (1-s) = adjusted a g s := by
  rw [adjusted, (reflection a s).1, sub_sub_cancel, h, adjusted]; ring

theorem calibrated_value (a : ℝ) (g : ℂ → ℂ) (s : ℂ)
    (h : (Complex.cos (a*s) * Complex.cos (a*(1-s)))^2 *
        Complex.exp (g s - (s-1/2)^4) = 1) : adjusted a g s = -1/2 := by
  unfold adjusted core
  rw [sub_eq_add_neg (g s), Complex.exp_add] at h
  linear_combination (-1/2 : ℂ) * h

theorem adjusted_mode {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : entireXi w = 0)
    (hi : w.im ≠ 0) {g : ℂ → ℂ} (hg : ContinuousAt g w) (x : ℂ) :
    ∃ m : ℕ, 0 < m ∧
      ResidueLimit (fun z => xiSlope z * ((z-1/2)*adjusted a g z) * Complex.exp (Complex.I*z*x))
        w (m * ((w-1/2)*adjusted a g w) * Complex.exp (Complex.I*w*x)) ∧
      (m : ℂ) * ((w-1/2)*adjusted a g w) * Complex.exp (Complex.I*w*x) ≠ 0 := by
  obtain ⟨m,hm,hl⟩ := xi_order_residue hw
  have hc : ContinuousAt (fun z => (z-1/2)*adjusted a g z) w := by
    unfold adjusted core
    fun_prop
  have he : ContinuousAt (fun z => Complex.exp (Complex.I*z*x)) w := by fun_prop
  refine ⟨m,hm,(hl.times hc).times he,mul_ne_zero
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') ?_) (Complex.exp_ne_zero _)⟩
  rw [adjusted, ← mul_assoc]
  apply mul_ne_zero (companion_ne ha hi)
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (cos_nonreal ?_))
    (cos_nonreal ?_)) (Complex.exp_ne_zero _)
  · simpa [Complex.mul_im] using mul_ne_zero ha.ne' hi
  · simp [Complex.mul_im, ha.ne', hi]

end Theorem11.Paper
#print axioms Theorem11.Paper.paired_lock
#print axioms Theorem11.Paper.extra_root
#print axioms Theorem11.Paper.quotient_obstruction
#print axioms Theorem11.Paper.single_lock_counterexample
#print axioms Theorem11.Paper.cot_normalized
#print axioms Theorem11.Paper.reflection
#print axioms Theorem11.Paper.nonzero_mode
#print axioms Theorem11.Paper.adjusted_reflection
#print axioms Theorem11.Paper.calibrated_value
#print axioms Theorem11.Paper.adjusted_mode
