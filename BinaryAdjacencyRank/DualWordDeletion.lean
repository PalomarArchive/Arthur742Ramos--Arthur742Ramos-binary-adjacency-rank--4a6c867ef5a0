module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.LinearAlgebra.Dimension.Finrank

public section
open scoped Classical BigOperators
universe u
namespace BinaryAdjacencyRank

/-- Delete at most dim(K)D coordinates so that every nonzero surviving
projection of a dual word has weight greater than D. Each deletion kills a
nonzero vector in the restriction kernel and strictly decreases its rank. -/
theorem exists_dual_word_deletion {I : Type u} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (D : ℕ) :
    ∃ J : Finset I, J.card ≤ Module.finrank (ZMod 2) K * D ∧
      ∀ v ∈ K, (((Finset.univ \ J).filter (fun i => v i ≠ 0)).card ≤ D) →
        ∀ i ∉ J, v i = 0 := by
  classical
  have main : ∀ n : ℕ, ∀ {I : Type u} [Fintype I] [DecidableEq I]
      (K : Submodule (ZMod 2) (I → ZMod 2)), Module.finrank (ZMod 2) K = n →
      ∃ J : Finset I, J.card ≤ n * D ∧
        ∀ v ∈ K, (((Finset.univ \ J).filter (fun i => v i ≠ 0)).card ≤ D) →
          ∀ i ∉ J, v i = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro I instI instEq K hdim
      by_cases hsmall : ∃ v : K, v ≠ 0 ∧ (Finset.univ.filter (fun i => v.val i ≠ 0)).card ≤ D
      · obtain ⟨v, hv, hvsmall⟩ := hsmall
        let S := Finset.univ.filter (fun i => v.val i ≠ 0)
        let I' := {i : I // i ∉ S}
        let R : K →ₗ[ZMod 2] (I' → ZMod 2) :=
          LinearMap.pi (fun i : I' => (LinearMap.proj i.val).comp K.subtype)
        have hRv : R v = 0 := by
          funext i
          have hi : v.val i.val = 0 := by
            by_contra hne
            exact i.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
          simpa only [R, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
            Submodule.subtype_apply, Pi.zero_apply] using hi
        have hker : 0 < Module.finrank (ZMod 2) R.ker := by
          apply (Module.finrank_pos_iff_exists_ne_zero (R := ZMod 2) (M := R.ker)).mpr
          refine ⟨⟨v, LinearMap.mem_ker.mpr hRv⟩, ?_⟩
          intro hz
          exact hv (congrArg (Subtype.val : R.ker → K) hz)
        have hdim' : Module.finrank (ZMod 2) R.range < n := by
          have hh := R.finrank_range_add_finrank_ker
          rw [hdim] at hh
          omega
        obtain ⟨J', hJ'card, hJ'⟩ := ih (Module.finrank (ZMod 2) R.range) hdim' R.range rfl
        let J := S ∪ J'.image (Subtype.val : I' → I)
        have hJcard : J.card ≤ n * D := by
          have himage := Finset.card_image_le (f := (Subtype.val : I' → I)) (s := J')
          have hunion := Finset.card_union_le S (J'.image (Subtype.val : I' → I))
          have hdimle : Module.finrank (ZMod 2) R.range + 1 ≤ n := hdim'
          have hmult := Nat.mul_le_mul_right D hdimle
          dsimp [J]
          change S.card ≤ D at hvsmall
          nlinarith only [hJ'card, himage, hunion, hvsmall, hmult]
        refine ⟨J, hJcard, ?_⟩
        intro w hw hweight i hi
        have hiS : i ∉ S := fun his => hi (Finset.mem_union_left _ his)
        let i' : I' := ⟨i, hiS⟩
        have hiJ' : i' ∉ J' := by
          intro hh
          exact hi (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i', hh, rfl⟩))
        let w' := R ⟨w, hw⟩
        have hw'range : w' ∈ R.range := ⟨⟨w, hw⟩, rfl⟩
        have hweight' : (((Finset.univ \ J').filter (fun j : I' => w' j ≠ 0)).card ≤ D) := by
          apply le_trans ?_ hweight
          let A := (Finset.univ \ J').filter (fun j : I' => w' j ≠ 0)
          calc
            A.card = (A.image (Subtype.val : I' → I)).card :=
              (Finset.card_image_of_injective A Subtype.val_injective).symm
            _ ≤ ((Finset.univ \ J).filter (fun j => w j ≠ 0)).card := by
              apply Finset.card_le_card
              intro j hj
              obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hj
              simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hj'
              simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
              refine ⟨?_, ?_⟩
              · intro hJ
                rcases Finset.mem_union.mp hJ with hS | hJ'
                · exact j'.property hS
                · obtain ⟨j'', hj'', heq⟩ := Finset.mem_image.mp hJ'
                  have heq' : j'' = j' := Subtype.ext heq
                  exact hj'.1 (heq' ▸ hj'')
              · simpa only [w', R, LinearMap.pi_apply, LinearMap.comp_apply,
                  LinearMap.proj_apply, Submodule.subtype_apply] using hj'.2
        have hh := hJ' w' hw'range hweight' i' hiJ'
        simpa only [w', R, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Submodule.subtype_apply, i'] using hh
      · refine ⟨∅, by simp, ?_⟩
        intro v hv hweight i hi
        have hvzero : (⟨v, hv⟩ : K) = 0 := by
          by_contra hne
          exact hsmall ⟨⟨v, hv⟩, hne, by simpa using hweight⟩
        have hh := congrArg (fun w : K => w.val i) hvzero
        simpa using hh
  exact main (Module.finrank (ZMod 2) K) K rfl

/-- If the dual contains the all-ones word, every surviving word other
than the two constant words has both weight and complementary weight above
D. The remaining coordinate set is nonempty under the explicit size budget. -/
theorem exists_dual_word_deletion_with_complements {I : Type u} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (D : ℕ)
    (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (hlarge : Module.finrank (ZMod 2) K * D < Fintype.card I) :
    ∃ J : Finset I, J.card ≤ Module.finrank (ZMod 2) K * D ∧ J.card < Fintype.card I ∧
      ∀ v ∈ K, (∃ i ∉ J, v i ≠ 0) → (∃ i ∉ J, v i ≠ 1) →
        D < ((Finset.univ \ J).filter (fun i => v i ≠ 0)).card ∧
        D < ((Finset.univ \ J).filter (fun i => v i ≠ 1)).card := by
  classical
  obtain ⟨J, hcard, hdelete⟩ := exists_dual_word_deletion K D
  refine ⟨J, hcard, hcard.trans_lt hlarge, ?_⟩
  intro v hv hnonzero hnonone
  constructor
  · by_contra h
    obtain ⟨i, hi, hvi⟩ := hnonzero
    exact hvi (hdelete v hv (by omega) i hi)
  · by_contra h
    let w : I → ZMod 2 := (fun _ => 1) - v
    have hw : w ∈ K := K.sub_mem hones hv
    have hweight : ((Finset.univ \ J).filter (fun i => w i ≠ 0)).card ≤ D := by
      have hh : ((Finset.univ \ J).filter (fun i => v i ≠ 1)).card ≤ D := by omega
      have hfilter : (Finset.univ \ J).filter (fun i => w i ≠ 0) =
          (Finset.univ \ J).filter (fun i => v i ≠ 1) := by
        apply Finset.filter_congr
        intro i hi
        change (1 - v i ≠ 0) ↔ v i ≠ 1
        rw [sub_ne_zero]
        exact ne_comm
      rw [hfilter]
      exact hh
    obtain ⟨i, hi, hvi⟩ := hnonone
    have hh := hdelete w hw hweight i hi
    have heq : v i = 1 := by
      have hh' : (1 : ZMod 2) - v i = 0 := hh
      exact (sub_eq_zero.mp hh').symm
    exact hvi heq

end BinaryAdjacencyRank
