module
public import BinaryAdjacencyRank.BinaryWeightSphere
public import BinaryAdjacencyRank.WeightSphereGap
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The binary indicator of the one value is the bit itself. -/
theorem binary_one_indicator (a : ZMod 2) : (if a = 1 then (1 : ZMod 2) else 0) = a := by
  by_cases h : a = 1
  · rw [if_pos h, h]
  · have ha := ZMod.val_lt a
    have hne : a.val ≠ 1 := by intro hv; exact h ((ZMod.val_eq_one (by norm_num) a).mp hv)
    have hz : a = 0 := (ZMod.val_eq_zero a).mp (by omega)
    rw [if_neg h, hz]

/-- The word-sphere Fourier coefficient is exactly the physical uniform
subset-sphere coefficient. This transfers the swap gap without losing mass. -/
theorem word_sphere_character_eq_subset_sphere {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (k : ℕ) :
    (∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
      ((Fintype.card I).choose k : ℝ) =
    ∑ s : Finset I, (if s ∈ (Finset.univ : Finset I).powersetCard k then
      (1 / (((Finset.univ : Finset I).powersetCard k).card : ℝ)) else 0) *
      binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0)) := by
  classical
  obtain ⟨e, he⟩ := exists_binary_word_support_equiv (I := I)
  rw [← e.sum_comp (fun s : Finset I =>
    (if s ∈ (Finset.univ : Finset I).powersetCard k then
      (1 / (((Finset.univ : Finset I).powersetCard k).card : ℝ)) else 0) *
      binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0)))]
  simp_rw [he]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.card_powersetCard, Finset.card_univ, Finset.mem_filter, Finset.mem_univ,
    binary_one_indicator]
  rw [Finset.sum_div, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> ring

/-- The source uniform spectral gap for the actual binary word sphere. -/
theorem central_word_sphere_mask_gap {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    |(∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
      ((Fintype.card I).choose k : ℝ)| ≤ 5 / 8 := by
  rw [word_sphere_character_eq_subset_sphere]
  exact central_weight_sphere_mask_gap v i j hij hvi hvj k hn hlo hhi
end BinaryAdjacencyRank
