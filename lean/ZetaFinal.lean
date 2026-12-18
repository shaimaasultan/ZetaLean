import ZetaHigher

/-! A5: the final assembly, with its one remaining premise made explicit.

A1–A4 are proved, so each route to `RiemannHypothesis` carries exactly one premise: a
subexponential cell-energy estimate. The theorems below have no other hypothesis. They do not
prove RH: `edge_exists_iff_rh` and `primeOnly_exists_iff_rh` show that each premise is itself
equivalent to RH, so supplying either one unconditionally is the open problem. -/
noncomputable section
namespace Theorem11.Final

open Theorem11.Energy

/-- **All prime powers.** The edge estimate at any one positive width implies RH. -/
theorem rh_of_edge {h : ℝ} (hh : 0 < h) (hv : Subexp h (FullPowers.edge h)) :
    RiemannHypothesis :=
  FullPowers.edge_implies_rh (Theorem11.Explicit.contourData hh) hv

/-- **Primes only.** The prime-only estimate at any one positive width implies RH. -/
theorem rh_of_primeOnly {h : ℝ} (hh : 0 < h) (hs : Subexp h (primeOnly h)) :
    RiemannHypothesis :=
  (Theorem11.Higher.primeOnly_iff_rh hh).mp hs

/-- The edge premise is exactly RH: it holds at some positive width iff RH holds. -/
theorem edge_exists_iff_rh :
    (∃ h : ℝ, 0 < h ∧ Subexp h (FullPowers.edge h)) ↔ RiemannHypothesis :=
  ⟨fun ⟨_, hh, hv⟩ => rh_of_edge hh hv,
    fun rh => ⟨1, one_pos, (Theorem11.Explicit.edge_subexp_iff_rh one_pos).mpr rh⟩⟩

/-- The prime-only premise is exactly RH: it holds at some positive width iff RH holds. -/
theorem primeOnly_exists_iff_rh :
    (∃ h : ℝ, 0 < h ∧ Subexp h (primeOnly h)) ↔ RiemannHypothesis :=
  ⟨fun ⟨_, hh, hs⟩ => rh_of_primeOnly hh hs,
    fun rh => ⟨1, one_pos, (Theorem11.Higher.primeOnly_iff_rh one_pos).mpr rh⟩⟩

end Theorem11.Final

#print axioms Theorem11.Final.rh_of_edge
#print axioms Theorem11.Final.rh_of_primeOnly
#print axioms Theorem11.Final.edge_exists_iff_rh
#print axioms Theorem11.Final.primeOnly_exists_iff_rh
