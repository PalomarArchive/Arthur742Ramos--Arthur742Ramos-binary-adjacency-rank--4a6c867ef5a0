module
public import BinaryAdjacencyRank.WeightSphereCounts
public import BinaryAdjacencyRank.SwapCancellation
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A uniform physical bank has exact event mass given by its count ratio. -/
theorem uniform_bank_event_mass {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (P : Ω → Prop) [DecidablePred P] :
    (∑ x : Ω, if P x then (if x ∈ B then (1 / (B.card : ℝ)) else 0) else 0) =
      ((B.filter P).card : ℝ) / B.card := by
  have hh := uniform_bank_image_atom B (fun x => decide (P x)) true
  simpa only [decide_eq_true_eq] using hh

/-- A nonconstant binary mask on a uniform fixed-weight sphere has an
exact two-coordinate swap gap, with no limiting approximation. -/
theorem weight_sphere_mask_gap {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ Fintype.card I) :
    |∑ s : Finset I, (if s ∈ (Finset.univ : Finset I).powersetCard k then
      (1 / (((Finset.univ : Finset I).powersetCard k).card : ℝ)) else 0) *
      binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0))| ≤
      1 - (2 : ℝ) * (Fintype.card I - 2).choose (k - 1) / (Fintype.card I).choose k := by
  classical
  let B := (Finset.univ : Finset I).powersetCard k
  let μ : Finset I → ℝ := fun s => if s ∈ B then (1 / (B.card : ℝ)) else 0
  let χ : Finset I → ℝ := fun s => binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0))
  let bad : Finset I → Prop := fun s => (i ∈ s ∧ j ∉ s) ∨ (j ∈ s ∧ i ∉ s)
  let σ : Finset I ≃ Finset I := Equiv.finsetCongr (Equiv.swap i j)
  have hμ (s : Finset I) : 0 ≤ μ s := by dsimp [μ]; split_ifs <;> positivity
  have hmass : (∑ s : Finset I, μ s) = 1 :=
    uniform_bank_mass B (Finset.powersetCard_nonempty.mpr (by simpa using hkn))
  have hinv (s : Finset I) : μ (σ s) = μ s := by
    simp only [μ, B, σ, Equiv.finsetCongr_apply, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, Finset.card_map]
  have hflip (s : Finset I) : χ (σ s) = if bad s then -χ s else χ s := by
    have hbit (l : I) : (if l ∈ σ s then (1 : ZMod 2) else 0) =
        if Equiv.swap i j l ∈ s then 1 else 0 := by
      simp only [σ, Equiv.finsetCongr_apply, Finset.mem_map_equiv, Equiv.symm_swap]
    have hbad : ((if i ∈ s then (1 : ZMod 2) else 0) ≠ (if j ∈ s then 1 else 0)) ↔ bad s := by
      by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> simp [bad, hi, hj]
    dsimp only [χ]
    simp_rw [hbit]
    simpa only [hbad] using binary_mask_swap_sign v (fun l => if l ∈ s then 1 else 0) i j hij hvi hvj
  have hh := character_gap_of_sign_reversing_equiv μ χ hμ hmass
    (fun s => (binarySign_abs _).le) bad σ hinv hflip
  have hbadmass : (∑ s : Finset I, if bad s then μ s else 0) =
      (2 : ℝ) * (Fintype.card I - 2).choose (k - 1) / (Fintype.card I).choose k := by
    rw [uniform_bank_event_mass]
    change (((B.filter bad).card : ℕ) : ℝ) / B.card = _
    rw [weight_sphere_disagreement_count Finset.univ i j (Finset.mem_univ _) (Finset.mem_univ _) hij k hk,
      Finset.card_powersetCard, Finset.card_univ, Nat.cast_mul, Nat.cast_ofNat]
  rw [hbadmass] at hh
  exact hh

/-- A uniform absolute spectral gap holds throughout the central weight
range for every nonconstant binary mask. -/
theorem central_weight_sphere_mask_gap {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (i j : I) (hij : i ≠ j) (hvi : v i = 1) (hvj : v j = 0)
    (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    |∑ s : Finset I, (if s ∈ (Finset.univ : Finset I).powersetCard k then
      (1 / (((Finset.univ : Finset I).powersetCard k).card : ℝ)) else 0) *
      binarySign (∑ l : I, v l * (if l ∈ s then 1 else 0))| ≤ 5 / 8 := by
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hk : 1 ≤ k := by
    by_contra h
    have hz : k = 0 := by omega
    simp only [hz, Nat.cast_zero] at hlo
    linarith only [hlo, hnR]
  have hkn : k ≤ Fintype.card I := by
    exact_mod_cast (show (k : ℝ) ≤ Fintype.card I by linarith only [hhi, hnR])
  have hh := weight_sphere_mask_gap v i j hij hvi hvj k hk hkn
  have hl := central_weight_disagreement_lower (Fintype.card I) k hn hlo hhi
  linarith only [hh, hl]
end BinaryAdjacencyRank
