module
public import BinaryAdjacencyRank.FrozenCoordinates
public import BinaryAdjacencyRank.DualWordDeletion
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- In the binary field, nonzero and equal to one are the same condition. -/
theorem binary_nonzero_iff_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  constructor
  · intro h
    by_contra h'
    have hh := binary_one_indicator a
    rw [if_neg h'] at hh
    exact h hh.symm
  · intro h
    rw [h]
    exact one_ne_zero

/-- The actual coordinate projection of a deleted dual code contains one,
has no larger dimension, and inherits both surviving distance bounds. -/
theorem exists_surviving_projected_code {C : Type*} [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (J : Finset C) (D : ℕ)
    (hdelete : ∀ v ∈ K, (∃ l ∉ J, v l ≠ 0) → (∃ l ∉ J, v l ≠ 1) →
      D < ((Finset.univ \ J).filter (fun l => v l ≠ 0)).card ∧
      D < ((Finset.univ \ J).filter (fun l => v l ≠ 1)).card) :
    ∃ R : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ J} → ZMod 2),
      (∀ v l, R v l = v l.val) ∧
      (fun _ => (1 : ZMod 2)) ∈ K.map R ∧
      Module.finrank (ZMod 2) (K.map R) ≤ Module.finrank (ZMod 2) K ∧
      ∀ v ∈ K.map R, v ≠ 0 → v ≠ (fun _ => 1) →
        D+1 ≤ min (Finset.univ.filter (fun l => v l = 1)).card
          (Fintype.card {l : C // l ∉ J}-(Finset.univ.filter (fun l => v l = 1)).card) := by
  classical
  let R : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ J} → ZMod 2) :=
    LinearMap.pi (fun l => LinearMap.proj l.val)
  refine ⟨R,fun _ _ => rfl,?_,Submodule.finrank_map_le R K,?_⟩
  · exact Submodule.mem_map.mpr ⟨(fun _ => 1),hones,rfl⟩
  · intro z hzK hz₀ hz₁
    obtain ⟨w,hwK,hw⟩ := Submodule.mem_map.mp hzK
    have hpoint (l : {l : C // l ∉ J}) : z l = w l.val := by rw [← hw]; rfl
    have hex₀ : ∃ l ∉ J, w l ≠ 0 := by
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hz₀
      refine ⟨l.val,l.property,?_⟩
      rw [← hpoint]
      exact hl
    have hex₁ : ∃ l ∉ J, w l ≠ 1 := by
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hz₁
      refine ⟨l.val,l.property,?_⟩
      rw [← hpoint]
      exact hl
    obtain ⟨hd₀,hd₁⟩ := hdelete w hwK hex₀ hex₁
    have hc₀ : (Finset.univ.filter (fun l => z l = 1)).card =
        ((Finset.univ \ J).filter (fun l => w l ≠ 0)).card := by
      simp_rw [← binary_nonzero_iff_one,hpoint]
      exact surviving_coordinate_filter_card J (fun l => w l ≠ 0)
    have hc₁ : (Finset.univ.filter (fun l => z l ≠ 1)).card =
        ((Finset.univ \ J).filter (fun l => w l ≠ 1)).card := by
      simp_rw [hpoint]
      exact surviving_coordinate_filter_card J (fun l => w l ≠ 1)
    have hcomp : (Finset.univ.filter (fun l => z l ≠ 1)).card =
        Fintype.card {l : C // l ∉ J}-(Finset.univ.filter (fun l => z l = 1)).card := by
      have heq : (Finset.univ.filter (fun l => z l ≠ 1)) =
          (Finset.univ : Finset {l : C // l ∉ J}) \ (Finset.univ.filter (fun l => z l = 1)) := by
        ext l
        simp
      rw [heq,Finset.card_sdiff_of_subset (Finset.filter_subset _ _),Finset.card_univ]
    rw [← hc₀] at hd₀
    rw [← hc₁,hcomp] at hd₁
    omega

/-- Dual-word deletion supplies the actual projected surviving code with
all quantitative size, dimension and distance conclusions together. -/
theorem exists_deleted_projected_code {C : Type*} [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (D : ℕ)
    (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (hlarge : Module.finrank (ZMod 2) K*D < Fintype.card C) :
    ∃ J : Finset C, J.card ≤ Module.finrank (ZMod 2) K*D ∧ J.card < Fintype.card C ∧
      ∃ R : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ J} → ZMod 2),
        (∀ v l, R v l = v l.val) ∧
        (fun _ => (1 : ZMod 2)) ∈ K.map R ∧
        Module.finrank (ZMod 2) (K.map R) ≤ Module.finrank (ZMod 2) K ∧
        ∀ v ∈ K.map R, v ≠ 0 → v ≠ (fun _ => 1) →
          D+1 ≤ min (Finset.univ.filter (fun l => v l = 1)).card
            (Fintype.card {l : C // l ∉ J}-(Finset.univ.filter (fun l => v l = 1)).card) := by
  obtain ⟨J,hJ,hJn,hdelete⟩ := exists_dual_word_deletion_with_complements K D hones hlarge
  exact ⟨J,hJ,hJn,exists_surviving_projected_code K hones J D hdelete⟩
end BinaryAdjacencyRank
