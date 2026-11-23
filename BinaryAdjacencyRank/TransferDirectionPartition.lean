module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A balanced ternary direction on an even controller set admits two
pairs of half-sized incidence sets, with complementary baseline loads. -/
theorem exists_transfer_direction_partition {I : Type*} [Fintype I] [DecidableEq I]
    (heven : Even (Fintype.card I)) (v : I → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hzero : ∑ i, v i = 0) :
    ∃ A B : Bool → Finset I,
      (∀ b, (A b).card = Fintype.card I / 2 ∧ (B b).card = Fintype.card I / 2) ∧
      (∀ b i, (if i ∈ A b then (1 : ℤ) else 0) - (if i ∈ B b then 1 else 0) = v i) ∧
      ∀ i, (if i ∈ B false then (1 : ℤ) else 0) + (if i ∈ A true then 1 else 0) = 1 := by
  classical
  let P := Finset.univ.filter fun i => v i = 1
  let N := Finset.univ.filter fun i => v i = -1
  let Z := Finset.univ.filter fun i => v i = 0
  have hvexp (i : I) : v i = (if v i = 1 then 1 else 0) - (if v i = -1 then 1 else 0) := by
    rcases hv i with h | h | h <;> simp [h]
  have hcounts : (P.card : ℤ) - N.card = 0 := by
    have hh := hzero
    rw [show (∑ i, v i) = ∑ i, ((if v i = 1 then 1 else 0) - (if v i = -1 then 1 else 0)) from
      Finset.sum_congr rfl (fun i _ => hvexp i)] at hh
    simpa [P, N, Finset.sum_sub_distrib] using hh
  have hPN : P.card = N.card := by omega
  have hcover : P.card + N.card + Z.card = Fintype.card I := by
    have hi (i : I) : (if v i = 1 then (1 : ℕ) else 0) +
        (if v i = -1 then 1 else 0) + (if v i = 0 then 1 else 0) = 1 := by
      rcases hv i with h | h | h <;> simp [h]
    have hh := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hi i)
    simpa [P, N, Z, Finset.sum_add_distrib] using hh
  have hZeven : Even Z.card := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - P.card, ?_⟩
    omega
  obtain ⟨Z₀, hZ₀, hZ₀card⟩ := Finset.exists_subset_card_eq (Nat.div_le_self Z.card 2)
  let Z₁ := Z \ Z₀
  have hZ₁card : Z₁.card = Z.card / 2 := by
    dsimp [Z₁]
    rw [Finset.card_sdiff_of_subset hZ₀, hZ₀card]
    obtain ⟨k, hk⟩ := hZeven
    omega
  have hmem₀ (i : I) (hi : i ∈ Z₀) : v i = 0 := (Finset.mem_filter.mp (hZ₀ hi)).2
  have hmem₁ (i : I) (hi : i ∈ Z₁) : v i = 0 :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hi).1).2
  let W : Bool → Finset I := fun b => if b then Z₁ else Z₀
  have hWcard (b : Bool) : (W b).card = Z.card / 2 := by cases b <;> assumption
  have hWzero (b : Bool) (i : I) (hi : i ∈ W b) : v i = 0 := by
    cases b
    · exact hmem₀ i hi
    · exact hmem₁ i hi
  have hdisjP (b : Bool) : Disjoint P (W b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hw
    have hp := (Finset.mem_filter.mp hi).2
    have hz := hWzero b i hw
    omega
  have hdisjN (b : Bool) : Disjoint N (W b) := by
    apply Finset.disjoint_left.mpr
    intro i hi hw
    have hp := (Finset.mem_filter.mp hi).2
    have hz := hWzero b i hw
    omega
  refine ⟨fun b => P ∪ W b, fun b => N ∪ W b, ?_, ?_, ?_⟩
  · intro b
    rw [Finset.card_union_of_disjoint (hdisjP b), Finset.card_union_of_disjoint (hdisjN b), hWcard]
    obtain ⟨k, hk⟩ := hZeven
    omega
  · intro b i
    have hz := hWzero b i
    rcases hv i with h | h | h <;> by_cases hw : i ∈ W b <;>
      simp [P, N, h, hw] at *
  · intro i
    rcases hv i with h | h | h
    · have h₀ : i ∉ Z₀ := by intro hi; have := hmem₀ i hi; omega
      have h₁ : i ∉ Z₁ := by intro hi; have := hmem₁ i hi; omega
      simp [P, N, W, h, h₀, h₁]
    · by_cases h₀ : i ∈ Z₀
      · have h₁ : i ∉ Z₁ := by simp [Z₁, h₀]
        simp [P, N, W, h, h₀, h₁]
      · have h₁ : i ∈ Z₁ := by simp [Z₁, Z, h, h₀]
        simp [P, N, W, h, h₀, h₁]
    · have h₀ : i ∉ Z₀ := by intro hi; have := hmem₀ i hi; omega
      have h₁ : i ∉ Z₁ := by intro hi; have := hmem₁ i hi; omega
      simp [P, N, W, h, h₀, h₁]
end BinaryAdjacencyRank
