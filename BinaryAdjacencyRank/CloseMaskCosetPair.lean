module
public import BinaryAdjacencyRank.BinaryMaskGeometry
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Choose the unique possible close complementary pair in a mask coset;
all remaining shifts have both weight and complementary weight above R. -/
theorem exists_close_code_coset_pair {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (D R : ℕ)
    (hdistance : ∀ c ∈ K, c ≠ 0 → c ≠ (fun _ => 1) →
      D ≤ (Finset.univ.filter (fun i => c i = 1)).card)
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I) (v : I → ZMod 2) :
    ∃ a ∈ K, ∀ b ∈ K, b ≠ a → b ≠ a + (fun _ => 1) →
      R < min (Finset.univ.filter (fun i => (v+b) i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => (v+b) i = 1)).card) := by
  classical
  by_cases h : ∃ a ∈ K, min (Finset.univ.filter (fun i => (v+a) i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => (v+a) i = 1)).card) ≤ R
  · obtain ⟨a,ha,hclose⟩ := h
    refine ⟨a,ha,?_⟩
    intro b hb hba hbcomp
    by_contra hfar
    have hcloseb : min (Finset.univ.filter (fun i => (v+b) i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => (v+b) i = 1)).card) ≤ R := by omega
    have hsum : (v+a)+(v+b) ∈ K := by
      have he : (v+a)+(v+b) = a+b := by
        calc
          _ = (v+v)+(a+b) := by abel
          _ = _ := by rw [ZModModule.add_self,zero_add]
      rw [he]
      exact K.add_mem ha hb
    rcases close_binary_coset_masks_are_complementary K hones D R hdistance hRD hRn
      (v+a) (v+b) hclose hcloseb hsum with he | he
    · exact hba (add_left_cancel he).symm
    · have he' : a = b + (fun _ => 1) := add_left_cancel (by simpa only [add_assoc] using he)
      have hh := congrArg (fun x : I → ZMod 2 => x + (fun _ => 1)) he'
      exact hbcomp (by simpa only [add_assoc,ZModModule.add_self,add_zero] using hh.symm)
  · refine ⟨0,K.zero_mem,?_⟩
    intro b hb _ _
    have hh : ¬min (Finset.univ.filter (fun i => (v+b) i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => (v+b) i = 1)).card) ≤ R :=
      fun hclose => h ⟨b,hb,hclose⟩
    omega

/-- Every nonconstant binary word has a coordinate on each side of its mask. -/
theorem exists_nonconstant_mask_cross_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (hv₀ : v ≠ 0) (hv₁ : v ≠ (fun _ => 1)) :
    ∃ i j : I, i ≠ j ∧ v i = 1 ∧ v j = 0 := by
  classical
  have hex₁ : ∃ i : I, v i = 1 := by
    by_contra h
    push_neg at h
    apply hv₀
    funext i
    have hh := binary_one_indicator (v i)
    rw [if_neg (h i)] at hh
    exact hh.symm
  have hex₀ : ∃ j : I, v j = 0 := by
    by_contra h
    push_neg at h
    apply hv₁
    funext j
    by_contra hj
    have hh := binary_one_indicator (v j)
    rw [if_neg hj] at hh
    exact h j hh.symm
  obtain ⟨i,hi⟩ := hex₁
  obtain ⟨j,hj⟩ := hex₀
  refine ⟨i,j,?_,hi,hj⟩
  intro he
  rw [he,hj] at hi
  exact zero_ne_one hi
end BinaryAdjacencyRank
