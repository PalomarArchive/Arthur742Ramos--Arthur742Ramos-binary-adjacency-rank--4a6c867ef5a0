module
public import BinaryAdjacencyRank.ProtectedSumsetCount
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Any combination fixed throughout a positive terminal class must
already be registered; this applies to the all-ones packet-sum record. -/
theorem terminal_constant_combination_registered {Ω C A : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (S : Finset Ω) (hmass : 0 < ∑ x ∈ S, μ x)
    (f : C → Ω → A) (K : Set C) (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ a, (∑ x ∈ S.filter (fun x => f c x = a), μ x) ≤ α * ∑ x ∈ S, μ x)
    (c : C) (a : A) (hc : ∀ x ∈ S, f c x = a) : c ∈ K := by
  classical
  by_contra h
  have hh := hflat c h a
  have hf : S.filter (fun x => f c x = a) = S := Finset.filter_true_of_mem hc
  rw [hf] at hh
  nlinarith only [hh, hmass, hα]

/-- Avoidance of the protected subspace makes every coefficient image
injective and every registered image disjoint from that subspace. -/
theorem generic_combination_protected_image {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E)
    (havoid : ∀ v : V, v ≠ 0 → L v ∉ D) (K : Submodule (ZMod 2) V) :
    Function.Injective L ∧ Disjoint D (K.map L) := by
  have hzero (v : V) (hv : L v ∈ D) : v = 0 := by
    by_contra h
    exact havoid v h hv
  have hL : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hh : L v ∈ D := by rw [hv]; exact D.zero_mem
    exact hzero v hh
  refine ⟨hL, ?_⟩
  rw [Submodule.disjoint_def]
  intro y hyD hyK
  obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hyK
  rw [hzero v hyD, map_zero]
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Genericity against the complete forbidden protected sumset makes
the registered linear image an isomorphic protected direct summand. -/
theorem generic_registered_protected_isomorphism {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype E] [DecidableEq E] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D : Set E).toFinset + S + S)
    (K : Submodule (ZMod 2) V) :
    Nonempty (K ≃ₗ[ZMod 2] (K.map L)) ∧ Disjoint D (K.map L) ∧
      Module.finrank (ZMod 2) (K.map L) = Module.finrank (ZMod 2) K := by
  classical
  have havoid (v : V) (hv : v ≠ 0) : L v ∉ D := by
    intro hD
    apply hgeneric v hv
    apply Finset.mem_add.mpr
    refine ⟨L v, ?_, 0, hS, by simp⟩
    apply Finset.mem_add.mpr
    exact ⟨L v, Set.mem_toFinset.mpr hD, 0, hS, by simp⟩
  obtain ⟨hL, hdisj⟩ := generic_combination_protected_image L D havoid K
  let e := Submodule.equivMapOfInjective L hL K
  exact ⟨⟨e⟩, hdisj, e.finrank_eq.symm⟩
end BinaryAdjacencyRank
