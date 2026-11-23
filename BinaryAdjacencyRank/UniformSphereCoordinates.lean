module
public import BinaryAdjacencyRank.ExchangeableSphereMean
public import BinaryAdjacencyRank.BinaryWeightSphere
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual uniform physical word-sphere law is normalized, nonnegative,
weight supported and invariant under every coordinate swap. -/
theorem uniform_word_sphere_law_data {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (hk : k ≤ Fintype.card I) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    let μ := fun x : I → ZMod 2 => if x ∈ B then 1 / (B.card : ℝ) else 0
    (∑ x, μ x) = 1 ∧ (∀ x, 0 ≤ μ x) ∧
      (∀ x, μ x ≠ 0 → (Finset.univ.filter (fun i => x i = 1)).card = k) ∧
      ∀ i j x, μ (fun l => x (Equiv.swap i j l)) = μ x := by
  classical
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  let μ := fun x : I → ZMod 2 => if x ∈ B then 1 / (B.card : ℝ) else 0
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [B]
    rw [binary_word_sphere_card]
    exact Nat.choose_pos hk
  refine ⟨uniform_bank_mass B hB,?_,?_,?_⟩
  · intro x
    dsimp only [μ]
    split_ifs <;> positivity
  · intro x hx
    have hxB : x ∈ B := by by_contra h; exact hx (if_neg h)
    exact (Finset.mem_filter.mp hxB).2
  · intro i j x
    have hw : (Finset.univ.filter (fun l => x (Equiv.swap i j l) = 1)).card =
        (Finset.univ.filter (fun l => x l = 1)).card := by
      have hh := Equiv.sum_comp (Equiv.swap i j) (fun l => if x l = 1 then (1 : ℕ) else 0)
      simpa only [Finset.sum_boole,Nat.cast_id] using hh
    simp only [μ,B,Finset.mem_filter,Finset.mem_univ,true_and,hw]

/-- The exact coordinate mean on the actual uniform weight-k word sphere. -/
theorem uniform_word_sphere_coordinate_mean {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (hk : k ≤ Fintype.card I) (j : I) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    (∑ x : I → ZMod 2, (if x ∈ B then 1 / (B.card : ℝ) else 0) *
      (if x j = 1 then (1 : ℝ) else 0)) = (k : ℝ) / Fintype.card I := by
  obtain ⟨hmass,_,hsupport,hswap⟩ := uniform_word_sphere_law_data k hk
  exact exchangeable_fixed_weight_coordinate_mean _ hmass k hsupport hswap j

/-- The exact coordinate character on the actual uniform weight-k sphere. -/
theorem uniform_word_sphere_coordinate_character {I : Type*} [Fintype I] [DecidableEq I]
    (k : ℕ) (hk : k ≤ Fintype.card I) (j : I) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    (∑ x : I → ZMod 2, (if x ∈ B then 1 / (B.card : ℝ) else 0) * binarySign (x j)) =
      1 - 2 * (k : ℝ) / Fintype.card I := by
  obtain ⟨hmass,_,hsupport,hswap⟩ := uniform_word_sphere_law_data k hk
  exact exchangeable_fixed_weight_coordinate_character _ hmass k hsupport hswap j
end BinaryAdjacencyRank
