module
public import BinaryAdjacencyRank.BinaryWeightSphere
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every binary mask has min(weight, complementary weight) disjoint pairs
with one coordinate inside the mask and one outside it. -/
theorem exists_disjoint_cross_mask_pairs {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) :
    let b := (Finset.univ.filter (fun i => v i = 1)).card
    ∃ p : (Fin (min b (Fintype.card I - b)) × Bool) ↪ I,
      ∀ j, v (p (j,false)) = 1 ∧ v (p (j,true)) = 0 := by
  classical
  let M := {i : I // v i = 1}
  let N := {i : I // v i ≠ 1}
  let b := (Finset.univ.filter (fun i => v i = 1)).card
  let r := min b (Fintype.card I - b)
  have hM : Fintype.card M = b := by simp only [M, b, Fintype.card_subtype]
  have hN : Fintype.card N = Fintype.card I - b := by
    have hc := (Finset.univ : Finset I).card_filter_add_card_filter_not (fun i => v i = 1)
    simp only [Finset.card_univ] at hc
    have hn : Fintype.card N = (Finset.univ.filter (fun i => ¬v i = 1)).card := by
      simp only [N, Fintype.card_subtype]
    rw [hn]
    dsimp only [b]
    omega
  let eM : Fin b ≃ M := (finCongr hM.symm).trans (Fintype.equivFin M).symm
  let eN : Fin (Fintype.card I - b) ≃ N := (finCongr hN.symm).trans (Fintype.equivFin N).symm
  let f : Fin r → I := fun j => (eM (Fin.castLE (Nat.min_le_left _ _) j)).val
  let g : Fin r → I := fun j => (eN (Fin.castLE (Nat.min_le_right _ _) j)).val
  have hf (j : Fin r) : v (f j) = 1 := (eM _).property
  have hg (j : Fin r) : v (g j) = 0 := by
    have hn : v (g j) ≠ 1 := (eN _).property
    have hval := ZMod.val_lt (v (g j))
    have hnot : (v (g j)).val ≠ 1 := by
      intro h
      exact hn ((ZMod.val_eq_one (by norm_num) _).mp h)
    exact (ZMod.val_eq_zero _).mp (by omega)
  have hfi : Function.Injective f := by
    intro j j' h
    have hh := eM.injective (Subtype.ext h)
    exact Fin.ext (congrArg (fun z : Fin b => z.val) hh)
  have hgi : Function.Injective g := by
    intro j j' h
    have hh := eN.injective (Subtype.ext h)
    exact Fin.ext (congrArg (fun z : Fin (Fintype.card I - b) => z.val) hh)
  let p : Fin r × Bool → I := fun jb => if jb.2 then g jb.1 else f jb.1
  have hpi : Function.Injective p := by
    rintro ⟨j,b₁⟩ ⟨j',b₂⟩ h
    cases b₁ <;> cases b₂
    · exact Prod.ext (hfi h) rfl
    · have hh := congrArg v h
      change v (f j) = v (g j') at hh
      rw [hf, hg] at hh
      exact False.elim (one_ne_zero hh)
    · have hh := congrArg v h
      change v (g j) = v (f j') at hh
      rw [hg, hf] at hh
      exact False.elim (zero_ne_one hh)
    · exact Prod.ext (hgi h) rfl
  exact ⟨⟨p,hpi⟩, fun j => ⟨hf j, hg j⟩⟩
end BinaryAdjacencyRank
