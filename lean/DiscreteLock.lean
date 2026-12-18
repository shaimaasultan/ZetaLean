import ZetaLean

/-! Finite weighted tests of the midpoint projection on one fixed grid.
    The analytic estimates for the contour are separate written arguments. -/
noncomputable section
open scoped ComplexConjugate
open Filter
open scoped Topology
namespace Theorem11.Discrete

/-- Relative real exponent at the saddle, before the absolute-value correction
    for the cosine factors when v > T. -/
theorem exponent_identity (T v q y a : ℝ) :
    -(T-v)^4 + 6*q^2*(T-v)^2 - q^4 + (y+4*a)*(T-v) -
      (-T^4 + (y+4*a)*T) =
    -v^2*((v-2*T)^2 + 2*T^2) - (y+4*a-4*T^3)*v +
      6*q^2*(T-v)^2 - q^4 := by ring

theorem reflected_exponent (T x a : ℝ) :
    -T^4 + (x-1+4*a)*T = (-T^4 + (x+4*a)*T) - T := by ring

def test (R : ℝ → ℂ) (h : ℝ) (c : ℕ → ℝ) (d : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (d+1), (c k : ℂ) * R (x + k*h)

theorem reflected_test {R : ℝ → ℂ} (hr : ∀ x, R (-x) = conj (R x))
    (h : ℝ) (c : ℕ → ℝ) (d : ℕ) (x : ℝ)
    (hl : ∀ k : ℕ, k ≤ d → R (x+k*h) = R (1-(x+k*h))) :
    test R h c d x = conj (test R h c d (x-1)) := by
  unfold test
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hl k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
    show 1-(x+k*h) = -(x-1+k*h) by ring, hr, map_mul, Complex.conj_ofReal]

theorem block_failure {R : ℝ → ℂ} (hr : ∀ x, R (-x) = conj (R x))
    {h : ℝ} {c : ℕ → ℝ} {d : ℕ} {x : ℝ}
    (gap : ‖test R h c d (x-1)‖ < ‖test R h c d x‖) :
    ∃ k : ℕ, k ≤ d ∧ R (x+k*h) ≠ R (1-(x+k*h)) := by
  by_contra! he
  rw [reflected_test hr h c d x he, Complex.norm_conj] at gap
  exact (lt_irrefl _ gap)

/-- If a sequence of blocks has the two normalized limits of the saddle
    calculation, there are failed nodes past every real threshold. -/
theorem unbounded_failure {R : ℝ → ℂ} (hr : ∀ x, R (-x) = conj (R x))
    {h r : ℝ} (hh : 0 < h) (c : ℕ → ℕ → ℝ) (d n : ℕ → ℕ) (b : ℕ → ℂ)
    (hn : Tendsto (fun j => ((n j : ℝ)+r)*h) atTop atTop)
    (hu : Tendsto (fun j => test R h (c j) (d j) (((n j : ℝ)+r)*h) / b j)
      atTop (𝓝 1))
    (hv : Tendsto (fun j => test R h (c j) (d j) (((n j : ℝ)+r)*h-1) / b j)
      atTop (𝓝 0)) (M : ℝ) :
    ∃ m : ℕ, M < ((m : ℝ)+r)*h ∧ R (((m : ℝ)+r)*h) ≠ R (1-((m : ℝ)+r)*h) := by
  have hlt := hv.norm.eventually_lt hu.norm (by norm_num)
  obtain ⟨j,hj,hm⟩ := (hlt.and (hn.eventually (eventually_gt_atTop M))).exists
  simp only [norm_div] at hj
  have hgap := lt_of_not_ge fun hge => (not_le_of_gt hj)
    (div_le_div_of_nonneg_right hge (norm_nonneg (b j)))
  obtain ⟨k,_,hk⟩ := block_failure hr hgap
  refine ⟨n j+k, ?_, ?_⟩
  · push_cast
    exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_right
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) hh.le)
  · rw [Nat.cast_add, show ((n j : ℝ)+k+r)*h = ((n j : ℝ)+r)*h+k*h by ring]
    exact hk

end Theorem11.Discrete
#print axioms Theorem11.Discrete.exponent_identity
#print axioms Theorem11.Discrete.reflected_exponent
#print axioms Theorem11.Discrete.reflected_test
#print axioms Theorem11.Discrete.block_failure
#print axioms Theorem11.Discrete.unbounded_failure
