module

public import BinaryAdjacencyRank.PhysicalBinaryLaw

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Expectations under the empirical mass function are the original
physical averages, with all repeated labels counted. -/
theorem physicalBinaryLaw_expectation {V E : Type*} [Fintype E]
    (f : V → E) (X : Finset V) (g : E → ℝ) :
    (∑ x : E, physicalBinaryLaw f X x * g x) = (∑ v ∈ X, g (f v)) / X.card := by
  have hsum := Finset.sum_fiberwise' X f g
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  simp only [physicalBinaryLaw, div_mul_eq_mul_div, ← Finset.sum_div, hsum]

/-- The probability of any label event is exactly its physical fraction. -/
theorem physicalBinaryLaw_event_mass {V E : Type*} [Fintype E]
    (f : V → E) (X : Finset V) (p : E → Prop) [DecidablePred p] :
    (∑ x : E, if p x then physicalBinaryLaw f X x else 0) =
      ((X.filter (fun v => p (f v))).card : ℝ) / X.card := by
  have h := physicalBinaryLaw_expectation f X (fun x => if p x then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one] using h

end BinaryAdjacencyRank
