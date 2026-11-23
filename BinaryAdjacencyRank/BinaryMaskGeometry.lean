module
public import BinaryAdjacencyRank.SphereCharacterTransfer
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The support of a binary sum is contained in the union of supports. -/
theorem binary_mask_add_support_subset {I : Type*} [Fintype I] [DecidableEq I]
    (v w : I → ZMod 2) :
    Finset.univ.filter (fun i => (v+w) i = 1) ⊆
      (Finset.univ.filter (fun i => v i = 1)) ∪ (Finset.univ.filter (fun i => w i = 1)) := by
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at *
  by_contra h
  push_neg at h
  have hv := binary_one_indicator (v i)
  have hw := binary_one_indicator (w i)
  rw [if_neg h.1] at hv
  rw [if_neg h.2] at hw
  change v i + w i = 1 at hi
  rw [← hv,← hw,zero_add] at hi
  exact zero_ne_one hi

/-- Hamming weight is subadditive for binary masks. -/
theorem binary_mask_add_weight_le {I : Type*} [Fintype I] [DecidableEq I]
    (v w : I → ZMod 2) :
    (Finset.univ.filter (fun i => (v+w) i = 1)).card ≤
      (Finset.univ.filter (fun i => v i = 1)).card + (Finset.univ.filter (fun i => w i = 1)).card := by
  exact (Finset.card_le_card (binary_mask_add_support_subset v w)).trans (Finset.card_union_le _ _)

/-- Complementing a binary mask changes its weight from b to n-b. -/
theorem binary_mask_complement_weight {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) :
    (Finset.univ.filter (fun i => v i + 1 = 1)).card =
      Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card := by
  classical
  have hh (i : I) : v i + 1 = 1 ↔ ¬v i = 1 := by
    constructor
    · intro h
      have hz : v i = 0 := (add_eq_right).mp h
      rw [hz]
      exact zero_ne_one
    · intro h
      have hz := binary_one_indicator (v i)
      rw [if_neg h] at hz
      rw [← hz,zero_add]
  simp_rw [hh]
  have hc := (Finset.univ : Finset I).card_filter_add_card_filter_not (fun i => v i = 1)
  rw [Finset.card_univ] at hc
  omega

/-- Two small representatives of the same code coset coincide when their
sum is below the dual distance and below the all-ones word length. -/
theorem small_binary_coset_representatives_unique {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (D R : ℕ)
    (hdistance : ∀ c ∈ K, c ≠ 0 → c ≠ (fun _ => 1) →
      D ≤ (Finset.univ.filter (fun i => c i = 1)).card)
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (v w : I → ZMod 2) (hv : (Finset.univ.filter (fun i => v i = 1)).card ≤ R)
    (hw : (Finset.univ.filter (fun i => w i = 1)).card ≤ R) (hvw : v+w ∈ K) : v = w := by
  have hweight := binary_mask_add_weight_le v w
  have hzero : v+w = 0 := by
    by_contra hz
    by_cases hones : v+w = (fun _ => 1)
    · rw [hones] at hweight
      simp at hweight
      omega
    · have hd := hdistance (v+w) hvw hz hones
      omega
  have hh := congrArg (fun a : I → ZMod 2 => a + w) hzero
  simpa only [add_assoc, ZModModule.add_self, add_zero, zero_add] using hh
/-- A code coset contains at most one complementary pair of masks close
to zero or to the all-ones word. -/
theorem close_binary_coset_masks_are_complementary {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (D R : ℕ)
    (hdistance : ∀ c ∈ K, c ≠ 0 → c ≠ (fun _ => 1) →
      D ≤ (Finset.univ.filter (fun i => c i = 1)).card)
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (v w : I → ZMod 2)
    (hv : min (Finset.univ.filter (fun i => v i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card) ≤ R)
    (hw : min (Finset.univ.filter (fun i => w i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card) ≤ R)
    (hvw : v+w ∈ K) : v = w ∨ v = w + (fun _ => 1) := by
  let one : I → ZMod 2 := fun _ => 1
  have hc (a : I → ZMod 2) :
      (Finset.univ.filter (fun i => (a+one) i = 1)).card =
      Fintype.card I - (Finset.univ.filter (fun i => a i = 1)).card :=
    binary_mask_complement_weight a
  have hvc := min_le_iff.mp hv
  have hwc := min_le_iff.mp hw
  rw [← hc v] at hvc
  rw [← hc w] at hwc
  rcases hvc with hv | hv <;> rcases hwc with hw | hw
  · exact Or.inl (small_binary_coset_representatives_unique K D R hdistance hRD hRn v w hv hw hvw)
  · apply Or.inr
    exact small_binary_coset_representatives_unique K D R hdistance hRD hRn v (w+one) hv hw
      (by simpa only [← add_assoc] using K.add_mem hvw hones)
  · have hh := small_binary_coset_representatives_unique K D R hdistance hRD hRn (v+one) w hv hw
      (by convert K.add_mem hvw hones using 1 <;> abel)
    have hh' := congrArg (fun a : I → ZMod 2 => a + one) hh
    exact Or.inr (by simpa only [add_assoc, ZModModule.add_self, add_zero] using hh')
  · have hh := small_binary_coset_representatives_unique K D R hdistance hRD hRn (v+one) (w+one) hv hw
      (by
        have he : (v+one)+(w+one) = v+w := by
          calc
            _ = (v+w)+(one+one) := by abel
            _ = _ := by rw [ZModModule.add_self,add_zero]
        rwa [he])
    exact Or.inl (add_right_cancel hh)
end BinaryAdjacencyRank
