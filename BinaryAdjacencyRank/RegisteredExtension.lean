module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Packet affine combinations are a linear map in the coefficient vector. -/
theorem exists_packet_combination_maps (m : ℕ) {Ω E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] (f : Fin m → Ω → E) :
    ∃ F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E,
      ∀ ω c, F ω c = ∑ j, c j • f j (ω j) := by
  refine ⟨fun ω => {
    toFun := fun c => ∑ j, c j • f j (ω j)
    map_add' := by intro c d; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := by intro a c; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] },
    fun _ _ => rfl⟩

/-- A nonempty heavy-atom child fixes one additional independent affine
combination, increases registered dimension by one, and retains all
previous registered combinations. -/
theorem registered_atom_child_extension {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (F : Ω → V →ₗ[ZMod 2] E) (K : Submodule (ZMod 2) V)
    (S T : Finset Ω) (hT : T ⊆ S) (hTne : T.Nonempty)
    (g : V → E) (hreg : ∀ ω ∈ S, ∀ v ∈ K, F ω v = g v)
    (c : V) (hc : c ∉ K) (a : E) (hfeature : ∀ ω ∈ T, F ω c = a) :
    Module.finrank (ZMod 2) (K ⊔ Submodule.span (ZMod 2) {c} : Submodule (ZMod 2) V) = Module.finrank (ZMod 2) K + 1 ∧
      ∃ g' : V →ₗ[ZMod 2] E, ∀ ω ∈ T, ∀ v ∈ K ⊔ Submodule.span (ZMod 2) {c}, F ω v = g' v := by
  classical
  refine ⟨Submodule.finrank_sup_span_singleton hc, ?_⟩
  obtain ⟨ω₀, hω₀⟩ := hTne
  refine ⟨F ω₀, ?_⟩
  intro ω hω v hv
  let D := F ω - F ω₀
  have hK : K ≤ D.ker := by
    intro u hu
    change F ω u - F ω₀ u = 0
    rw [hreg ω (hT hω) u hu, hreg ω₀ (hT hω₀) u hu, sub_self]
  have hDc : c ∈ D.ker := by
    change F ω c - F ω₀ c = 0
    rw [hfeature ω hω, hfeature ω₀ hω₀, sub_self]
  have hspan : Submodule.span (ZMod 2) {c} ≤ D.ker := by
    apply Submodule.span_le.mpr
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact hDc
  have hDv := (sup_le hK hspan) hv
  change F ω v - F ω₀ v = 0 at hDv
  exact sub_eq_zero.mp hDv
end BinaryAdjacencyRank
