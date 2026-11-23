module
public import BinaryAdjacencyRank.FiniteTupleTargets
public import BinaryAdjacencyRank.ExceptionalSpanWitness
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Terminal anti-concentration bounds positive exceptional quotient-span
dimension without paying the original-law conditioning cost. -/
theorem exceptional_positive_dimension_mass_bound {Ω V E Q : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (F : Ω → V →ₗ[ZMod 2] E)
    (π : V →ₗ[ZMod 2] Q) (S : Finset E) (p : ℝ) (hp : 0 ≤ p)
    (hanti : ∀ v, π v ≠ 0 → ∀ a, (∑ x : Ω, if F x v = a then μ x else 0) ≤ p)
    [DecidablePred (fun x : Ω => 0 < Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})))] :
    (∑ x : Ω, if 0 < Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})) then μ x else 0) ≤
      (Fintype.card V : ℝ) * S.card * p := by
  classical
  let Bad : V → Ω → Prop := fun v x => π v ≠ 0 ∧ F x v ∈ S
  let P : Ω → Prop := fun x => ∃ v, Bad v x
  letI : DecidablePred P := fun _ => Classical.propDecidable _
  letI : ∀ v, DecidablePred (Bad v) := fun _ _ => Classical.propDecidable _
  have hs (v : V) : (∑ x : Ω, if Bad v x then μ x else 0) ≤ (S.card : ℝ) * p := by
    by_cases hv : π v = 0
    · simp only [Bad, hv, ne_self_iff_false, false_and, ite_false, Finset.sum_const_zero]
      positivity
    · simp only [Bad, ne_eq, hv, not_false_eq_true, true_and]
      exact finite_image_event_mass_bound μ (fun x => F x v) S p (hanti v hv)
  have hw := finite_weighted_event_mass_mono μ hμ
    (fun x => 0 < Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S}))) P
    (fun x h => exists_nonzero_exceptional_quotient_witness π (F x) (S : Set E) h)
  have hu := finite_weighted_event_union_bound μ hμ Bad
  calc
    _ ≤ ∑ x : Ω, if P x then μ x else 0 := hw
    _ ≤ ∑ v : V, ∑ x : Ω, if Bad v x then μ x else 0 := hu
    _ ≤ ∑ _v : V, (S.card : ℝ) * p := Finset.sum_le_sum (fun v _ => hs v)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- The exact factor two from forgetting affine constant bits is absorbed
by the finite coefficient/forbidden-set entropy budget. -/
theorem first_tail_exponential_budget (N S : ℕ) (A B u c z : ℝ)
    (hN : (N : ℝ) ≤ Real.exp A) (hS : (S : ℝ) ≤ Real.exp B)
    (hbudget : A + B + Real.log 2 ≤ (u - c) * z) :
    (N : ℝ) * S * (2 * Real.exp (-u * z)) ≤ Real.exp (-c * z) := by
  have htwo : 2 * Real.exp (-u * z) = Real.exp (Real.log 2 - u * z) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv, ← Real.exp_neg]
    simp only [neg_mul]
  calc
    _ ≤ Real.exp A * Real.exp B * (2 * Real.exp (-u * z)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hN hS (by positivity) (Real.exp_pos _).le) (by positivity)
    _ = Real.exp (A + B + Real.log 2 - u * z) := by
      rw [htwo, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hbudget])

/-- The small exceptional-dimension event has an exponential bound in
the terminal candidate law, with its explicit finite entropy budget. -/
theorem exceptional_positive_dimension_exponential_bound {Ω V E Q : Type*}
    [Fintype Ω] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (F : Ω → V →ₗ[ZMod 2] E)
    (π : V →ₗ[ZMod 2] Q) (S : Finset E) (A B u c z : ℝ)
    (hanti : ∀ v, π v ≠ 0 → ∀ a, (∑ x : Ω, if F x v = a then μ x else 0) ≤ 2 * Real.exp (-u * z))
    (hN : (Fintype.card V : ℝ) ≤ Real.exp A) (hS : (S.card : ℝ) ≤ Real.exp B)
    (hbudget : A + B + Real.log 2 ≤ (u - c) * z)
    [DecidablePred (fun x : Ω => 0 < Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})))] :
    (∑ x : Ω, if 0 < Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : V | F x v ∈ S})) then μ x else 0) ≤ Real.exp (-c * z) := by
  exact (exceptional_positive_dimension_mass_bound μ hμ F π S (2 * Real.exp (-u * z))
    (by positivity) hanti).trans (first_tail_exponential_budget (Fintype.card V) S.card A B u c z hN hS hbudget)
end BinaryAdjacencyRank
