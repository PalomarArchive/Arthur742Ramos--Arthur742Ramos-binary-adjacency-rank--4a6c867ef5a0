module

public import Mathlib.Analysis.MeanInequalities

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Equal-exponent finite Hölder, in the form needed for the first block
of independent summands. The uniform moment bound avoids taking roots. -/
theorem sum_prod_le_of_uniform_moments {I K : Type*} [Fintype I] [Nonempty I]
    (s : Finset K) (a : I → K → ℝ) (M : ℝ)
    (ha : ∀ i k, k ∈ s → 0 ≤ a i k)
    (hmoment : ∀ i, ∑ k ∈ s, (a i k) ^ Fintype.card I ≤ M) :
    ∑ k ∈ s, ∏ i, a i k ≤ M := by
  have hcard : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hpoint (k : K) (hk : k ∈ s) :
      (∏ i, a i k) ≤ ∑ i, (Fintype.card I : ℝ)⁻¹ * (a i k) ^ Fintype.card I := by
    have h := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset I)
      (fun _ => (Fintype.card I : ℝ)⁻¹) (fun i => (a i k) ^ Fintype.card I)
      (fun _ _ => by positivity) (by simp [hcard]) (fun i _ => pow_nonneg (ha i k hk) _)
    simpa only [Real.pow_rpow_inv_natCast (ha _ k hk) Fintype.card_ne_zero] using h
  calc
    _ ≤ ∑ k ∈ s, ∑ i, (Fintype.card I : ℝ)⁻¹ * (a i k) ^ Fintype.card I :=
      Finset.sum_le_sum hpoint
    _ = ∑ i, (Fintype.card I : ℝ)⁻¹ * ∑ k ∈ s, (a i k) ^ Fintype.card I := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ _ : I, (Fintype.card I : ℝ)⁻¹ * M :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hmoment i) (by positivity))
    _ = M := by simp [hcard]

/-- A moment bound for the first block and a spectral gap for the remaining
block bound every nontrivial-character contribution to inversion. -/
theorem fourier_product_remainder_bound {I J K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Fintype K] [Zero K]
    (a : I → K → ℝ) (b : J → K → ℝ) (χ : K → ℝ) (M q : ℝ)
    (hq : 0 ≤ q) (hχ : ∀ k, |χ k| ≤ 1) (hχ₀ : χ 0 = 1)
    (ha₀ : ∀ i, a i 0 = 1) (hb₀ : ∀ j, b j 0 = 1)
    (hmoment : ∀ i, ∑ k, |a i k| ^ Fintype.card I ≤ M)
    (hgap : ∀ j k, k ≠ 0 → |b j k| ≤ q) :
    |(∑ k, χ k * (∏ i, a i k) * (∏ j, b j k)) - 1| ≤ M * q ^ Fintype.card J := by
  let s := (Finset.univ : Finset K).erase 0
  have hz : χ 0 * (∏ i, a i 0) * (∏ j, b j 0) = 1 := by simp [hχ₀, ha₀, hb₀]
  have heq : (∑ k, χ k * (∏ i, a i k) * (∏ j, b j k)) - 1 =
      ∑ k ∈ s, χ k * (∏ i, a i k) * (∏ j, b j k) := by
    have h := Finset.sum_erase_add (Finset.univ : Finset K)
      (fun k => χ k * (∏ i, a i k) * (∏ j, b j k)) (Finset.mem_univ 0)
    rw [hz] at h
    dsimp [s]
    linarith only [h]
  have hmom (i : I) : ∑ k ∈ s, |a i k| ^ Fintype.card I ≤ M := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun k _ _ => by positivity)) (hmoment i)
  have hholder := sum_prod_le_of_uniform_moments s (fun i k => |a i k|) M
    (fun _ _ _ => abs_nonneg _) hmom
  rw [heq]
  calc
    _ ≤ ∑ k ∈ s, |χ k * (∏ i, a i k) * (∏ j, b j k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, (∏ i, |a i k|) * q ^ Fintype.card J := by
      apply Finset.sum_le_sum
      intro k hk
      have hk₀ : k ≠ 0 := (Finset.mem_erase.mp hk).1
      have hprod : (∏ j, |b j k|) ≤ q ^ Fintype.card J := by
        calc
          _ ≤ ∏ _ : J, q := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hgap j k hk₀)
          _ = _ := by simp
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      exact mul_le_mul (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ k) (Finset.prod_nonneg (fun (i : I) _ => abs_nonneg (a i k))))
        hprod (by positivity) (by positivity)
    _ = (∑ k ∈ s, ∏ i, |a i k|) * q ^ Fintype.card J := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hholder (pow_nonneg hq _)

end BinaryAdjacencyRank
