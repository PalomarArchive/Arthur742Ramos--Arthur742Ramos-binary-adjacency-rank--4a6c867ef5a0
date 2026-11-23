module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite cover has a cell holding at least the average number of elements
of the covered set. Cells need not be disjoint. -/
theorem exists_large_cover_cell {V I : Type*}
    (A : Finset V) (hA : A.Nonempty) (C : Finset I) (B : I → Finset V)
    (hcover : A ⊆ C.biUnion B) :
    ∃ i ∈ C, A.card ≤ C.card * (B i).card := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp (hcover ha)
  obtain ⟨i₀, hi₀, hmax⟩ := C.exists_max_image (fun i => (B i).card) ⟨i, hi⟩
  refine ⟨i₀, hi₀, ?_⟩
  calc
    A.card ≤ (C.biUnion B).card := Finset.card_le_card hcover
    _ ≤ ∑ i ∈ C, (B i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ C, (B i₀).card := Finset.sum_le_sum hmax
    _ = C.card * (B i₀).card := by simp

/-- A subset of a binary affine coset spans at most twice as many elements as
the underlying subgroup. This is the small-span step used after PFR in §2.1. -/
theorem span_card_le_twice_subspace_of_coset {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] (H : Submodule (ZMod 2) E) (v : E)
    (A : Finset E) (hcoset : ∀ x ∈ A, x - v ∈ H) :
    Nat.card (Submodule.span (ZMod 2) (A : Set E)) ≤ 2 * Nat.card H := by
  let T : (H × ZMod 2) →ₗ[ZMod 2] E :=
    { toFun := fun x => (x.1 : E) + x.2 • v
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := by
        intro c x
        simp [smul_add, smul_smul] }
  have hspan : Submodule.span (ZMod 2) (A : Set E) ≤ LinearMap.range T := by
    apply Submodule.span_le.mpr
    intro x hx
    refine ⟨(⟨x - v, hcoset x hx⟩, 1), ?_⟩
    simp [T]
  have hcard₁ : Nat.card (Submodule.span (ZMod 2) (A : Set E)) ≤ Nat.card (LinearMap.range T) := by
    exact Nat.card_le_card_of_injective (Submodule.inclusion hspan)
      (Submodule.inclusion_injective hspan)
  have hcard₂ : Nat.card (LinearMap.range T) ≤ Nat.card (H × ZMod 2) := by
    exact Nat.card_le_card_of_surjective T.rangeRestrict (by rintro ⟨x, y, rfl⟩; exact ⟨y, rfl⟩)
  calc
    _ ≤ Nat.card (H × ZMod 2) := hcard₁.trans hcard₂
    _ = 2 * Nat.card H := by simp [Nat.card_prod, mul_comm]

end BinaryAdjacencyRank
