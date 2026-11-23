module
public import BinaryAdjacencyRank.ConditionalClassLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning independent finite laws on a product event preserves
independence and gives the exact two normalized restricted laws. -/
theorem conditioned_product_rectangle_factorization {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (ν : X → ℝ) (S : Finset Ω) (T : Finset X)
    (hS : 0 < ∑ ω ∈ S, μ ω) (hT : 0 < ∑ x ∈ T, ν x) :
    let Z := ∑ p : Ω × X, if p.1 ∈ S ∧ p.2 ∈ T then μ p.1*ν p.2 else 0
    0 < Z ∧ ∀ ω x,
      (if ω ∈ S ∧ x ∈ T then μ ω*ν x else 0)/Z =
        (if ω ∈ S then μ ω/(∑ η ∈ S, μ η) else 0)*
        (if x ∈ T then ν x/(∑ y ∈ T, ν y) else 0) := by
  classical
  dsimp only
  have hs : (∑ ω : Ω, if ω ∈ S then μ ω else 0) = ∑ ω ∈ S, μ ω := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have ht : (∑ x : X, if x ∈ T then ν x else 0) = ∑ x ∈ T, ν x := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hif (ω : Ω) (x : X) : (if ω ∈ S ∧ x ∈ T then μ ω*ν x else 0) =
      (if ω ∈ S then μ ω else 0)*(if x ∈ T then ν x else 0) := by
    by_cases hω : ω ∈ S <;> by_cases hx : x ∈ T <;> simp only [hω,hx,and_self,ite_true,ite_false,and_false,false_and,mul_zero,zero_mul]
  have hZ : (∑ p : Ω × X, if p.1 ∈ S ∧ p.2 ∈ T then μ p.1*ν p.2 else 0) =
      (∑ ω ∈ S, μ ω)*(∑ x ∈ T, ν x) := by
    rw [Fintype.sum_prod_type]
    simp_rw [hif]
    rw [← Finset.sum_mul_sum,hs,ht]
  refine ⟨by rw [hZ]; exact mul_pos hS hT,?_⟩
  intro ω x
  rw [hZ,hif]
  by_cases hω : ω ∈ S <;> by_cases hx : x ∈ T <;>
    simp only [hω,hx,ite_true,ite_false,mul_zero,zero_mul,zero_div]
  ring

/-- A class on which a row-conditioning event is constant has the exact
product of its candidate law and conditioned row law. Extra fixed traces
on the rows can be included in the same event. -/
theorem constant_class_event_product_factorization {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (ν : X → ℝ) (S : Finset Ω) (T : Finset X) (E : Ω → X → Prop)
    (hS : 0 < ∑ ω ∈ S, μ ω) (hT : 0 < ∑ x ∈ T, ν x)
    (hE : ∀ ω ∈ S, ∀ x, E ω x ↔ x ∈ T) :
    let Z := ∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1*ν p.2 else 0
    0 < Z ∧ ∀ ω x,
      (if ω ∈ S ∧ E ω x then μ ω*ν x else 0)/Z =
        (if ω ∈ S then μ ω/(∑ η ∈ S, μ η) else 0)*
        (if x ∈ T then ν x/(∑ y ∈ T, ν y) else 0) := by
  classical
  have hif (ω : Ω) (x : X) : (if ω ∈ S ∧ E ω x then μ ω*ν x else 0) =
      (if ω ∈ S ∧ x ∈ T then μ ω*ν x else 0) := by
    by_cases hω : ω ∈ S
    · simp only [hω,true_and,hE ω hω x]
    · simp only [hω,false_and,ite_false]
  have hsum : (∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1*ν p.2 else 0) =
      ∑ p : Ω × X, if p.1 ∈ S ∧ p.2 ∈ T then μ p.1*ν p.2 else 0 :=
    Finset.sum_congr rfl (fun p _ => hif p.1 p.2)
  dsimp only
  rw [hsum]
  constructor
  · exact (conditioned_product_rectangle_factorization μ ν S T hS hT).1
  · intro ω x
    rw [hif]
    exact (conditioned_product_rectangle_factorization μ ν S T hS hT).2 ω x
end BinaryAdjacencyRank
