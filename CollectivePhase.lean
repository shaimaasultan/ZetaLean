import GammaLock

open scoped BigOperators
namespace Theorem11.CenteredWave

/-- Bound all paired absolute cross terms by one row bound. -/
theorem phase_rows {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (K : ι → ι → ℝ) (R : ℝ) (hp : ∀ i j, 0 ≤ K i j)
    (hs : ∀ i j, K i j = K j i)
    (hr : ∀ i ∈ s, ∑ j ∈ s, K i j ≤ R) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * a i * a j) ≤ R * ∑ i ∈ s, (a i)^2 := by
  have h : (∑ i ∈ s, ∑ j ∈ s, K i j * (a i)^2) ≤ R * ∑ i ∈ s, (a i)^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i hi) (sq_nonneg _)
  have ht : (∑ i ∈ s, ∑ j ∈ s, K i j * (a j)^2) ≤ R * ∑ i ∈ s, (a i)^2 := by
    rw [Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) h
    rw [hs j i]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (K i j * (a i)^2 + K i j * (a j)^2) / 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      nlinarith [mul_nonneg (hp i j) (sq_nonneg (a i - a j))]
    _ ≤ _ := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      linarith

theorem phase_nonzero (m z : ℂ) (h : ‖m*z-1‖ < 1) : z ≠ 0 := by
  intro hz
  simp [hz] at h

end Theorem11.CenteredWave
#print axioms Theorem11.CenteredWave.phase_rows
#print axioms Theorem11.CenteredWave.phase_nonzero
