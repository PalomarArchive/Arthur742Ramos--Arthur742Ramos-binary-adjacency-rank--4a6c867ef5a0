module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A generating set of span dimension at least q contains q independent
generators, with their actual membership witnesses retained. -/
theorem exists_independent_span_generators {B : Type*} [AddCommGroup B]
    [Module (ZMod 2) B] [Module.Finite (ZMod 2) B]
    (S : Set B) (q : ℕ) (hq : q ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) S)) :
    ∃ b : Fin q → B, LinearIndependent (ZMod 2) b ∧ ∀ i, b i ∈ S := by
  classical
  obtain ⟨f, hf, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) S
  refine ⟨f ∘ Fin.castLE hq, hli.comp _ (Fin.castLE_injective hq), ?_⟩
  intro i
  exact hf _

/-- Exceptional quotient-span dimension supplies independent original
coefficient vectors whose actual form values lie in the forbidden set. -/
theorem exists_exceptional_coefficient_witnesses {V B E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [Module.Finite (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    (π : V →ₗ[ZMod 2] B) (L : V →ₗ[ZMod 2] E) (S : Set E) (q : ℕ)
    (hq : q ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (π '' {v : V | L v ∈ S}))) :
    ∃ c : Fin q → V, LinearIndependent (ZMod 2) c ∧ ∀ i, L (c i) ∈ S := by
  classical
  obtain ⟨b, hli, hb⟩ := exists_independent_span_generators (π '' {v : V | L v ∈ S}) q hq
  have hex (i : Fin q) : ∃ v : V, L v ∈ S ∧ π v = b i := hb i
  choose c hc hπ using hex
  refine ⟨c, LinearIndependent.of_comp π ?_, hc⟩
  simpa only [Function.comp_def, hπ] using hli
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Positive exceptional quotient-span dimension has a witness outside
the registered coefficient kernel, as required by terminal anti-concentration. -/
theorem exists_nonzero_exceptional_quotient_witness {V B E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup B] [Module (ZMod 2) B]
    [Module.Finite (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    (π : V →ₗ[ZMod 2] B) (L : V →ₗ[ZMod 2] E) (S : Set E)
    (hpos : 0 < Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (π '' {v : V | L v ∈ S}))) :
    ∃ v : V, π v ≠ 0 ∧ L v ∈ S := by
  obtain ⟨b, hli, hb⟩ := exists_independent_span_generators (π '' {v : V | L v ∈ S}) 1 hpos
  have hne : b 0 ≠ 0 := by simpa using (linearIndependent_unique_iff.mp hli)
  obtain ⟨v, hv, hπ⟩ := hb 0
  refine ⟨v, ?_, hv⟩
  rw [hπ]
  exact hne
end BinaryAdjacencyRank
