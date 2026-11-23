module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Density bounds on a dependent product of physical bank subtypes
extend to the ambient tuples with their literal zero-supported bank laws. -/
theorem uniform_subtype_exposure_density {C P Ω : Type*}
    [Fintype C] [Fintype P] [DecidableEq Ω]
    (T : P → Finset Ω) (ν : C → ℝ) (f : C → P → Ω)
    (hf : ∀ c p, f c p ∈ T p) (ρ : ℝ)
    (hpoint : ∀ ω : ∀ p, T p,
      (1-ρ)*(1/(Fintype.card (∀ p, T p):ℝ)) ≤
        (∑ c, if (fun p => (⟨f c p,hf c p⟩:T p))=ω then ν c else 0) ∧
      (∑ c, if (fun p => (⟨f c p,hf c p⟩:T p))=ω then ν c else 0) ≤
        (1+ρ)*(1/(Fintype.card (∀ p, T p):ℝ))) :
    ∀ ω : P → Ω,
      (1-ρ)*(∏ p, if ω p ∈ T p then (1:ℝ)/(T p).card else 0) ≤
        (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤
        (1+ρ)*(∏ p, if ω p ∈ T p then (1:ℝ)/(T p).card else 0) := by
  classical
  intro ω
  by_cases hω : ∀ p, ω p ∈ T p
  · let ω' : ∀ p, T p := fun p => ⟨ω p,hω p⟩
    have hevent (c : C) : (fun p => (⟨f c p,hf c p⟩:T p))=ω' ↔ f c=ω := by
      constructor
      · intro hh
        funext p
        exact congrArg Subtype.val (congrFun hh p)
      · intro hh
        funext p
        apply Subtype.ext
        exact congrFun hh p
    have hmass : (1/(Fintype.card (∀ p, T p):ℝ))=∏ p, (1:ℝ)/(T p).card := by
      rw [Fintype.card_pi,Nat.cast_prod]
      simp only [Fintype.card_coe,one_div,Finset.prod_inv_distrib]
    have hh := hpoint ω'
    simp only [hevent,hmass] at hh
    simpa only [if_pos (hω _)] using hh
  · obtain ⟨p,hp⟩ := not_forall.mp hω
    have hprod : (∏ p, if ω p ∈ T p then (1:ℝ)/(T p).card else 0)=0 :=
      Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
    have hevent (c : C) : f c ≠ ω := by
      intro hh
      apply hp
      rw [← congrFun hh p]
      exact hf c p
    simp only [hprod,hevent,if_false,Finset.sum_const_zero,mul_zero,le_refl,and_self]
end BinaryAdjacencyRank
