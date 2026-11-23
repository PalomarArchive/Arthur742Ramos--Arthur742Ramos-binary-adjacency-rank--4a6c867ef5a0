module

public import BinaryAdjacencyRank.FourierHolder

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The majority-coset frequency split from Lemma 5. On frequencies hitting
some majority exceptional set all minority factors are small; elsewhere all
majority factors are small. Holder controls the former contribution. -/
theorem majority_frequency_product_bound {I J K : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Fintype K] (a : I → K → ℝ) (b : J → K → ℝ) (χ : K → ℝ)
    (G : Finset K) (δ M : ℝ) (hδ : 0 ≤ δ) (hχ : ∀ k, |χ k| ≤ 1)
    (hb : ∀ j k, |b j k| ≤ 1)
    (hminor : ∀ k ∈ G, ∀ j, |b j k| ≤ δ)
    (hmajor : ∀ k ∉ G, ∀ i, |a i k| ≤ δ)
    (hmoment : ∀ i, ∑ k : K, |a i k| ^ Fintype.card I ≤ M) :
    |∑ k : K, χ k * (∏ i, a i k) * (∏ j, b j k)| ≤
      M * δ ^ Fintype.card J + Fintype.card K * δ ^ Fintype.card I := by
  have hholder := sum_prod_le_of_uniform_moments (Finset.univ : Finset K)
    (fun i k => |a i k|) M (fun _ _ _ => abs_nonneg _) hmoment
  have hpoint (k : K) : |χ k * (∏ i, a i k) * (∏ j, b j k)| ≤
      (∏ i, |a i k|) * δ ^ Fintype.card J + δ ^ Fintype.card I := by
    rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
    have ha₀ : 0 ≤ ∏ i, |a i k| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hb₀ : 0 ≤ ∏ j, |b j k| := Finset.prod_nonneg (fun _ _ => abs_nonneg _)
    have hχa : |χ k| * (∏ i, |a i k|) ≤ ∏ i, |a i k| := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ k) ha₀
    by_cases hk : k ∈ G
    · have hp : (∏ j, |b j k|) ≤ δ ^ Fintype.card J := by
        calc
          _ ≤ ∏ _j : J, δ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hminor k hk j)
          _ = _ := by simp
      have hh := mul_le_mul hχa hp hb₀ ha₀
      linarith only [hh, pow_nonneg hδ (Fintype.card I)]
    · have hpA : (∏ i, |a i k|) ≤ δ ^ Fintype.card I := by
        calc
          _ ≤ ∏ _i : I, δ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hmajor k hk i)
          _ = _ := by simp
      have hpB : (∏ j, |b j k|) ≤ 1 := by
        have hh : (∏ j : J, |b j k|) ≤ ∏ _j : J, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun (j : J) _ => abs_nonneg (b j k)) (fun j _ => hb j k)
        simpa only [Finset.prod_const_one] using hh
      have hh := mul_le_mul (hχa.trans hpA) hpB hb₀ (pow_nonneg hδ _)
      have hnonneg := mul_nonneg ha₀ (pow_nonneg hδ (Fintype.card J))
      nlinarith only [hh, hnonneg]
  calc
    _ ≤ ∑ k : K, |χ k * (∏ i, a i k) * (∏ j, b j k)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : K, ((∏ i, |a i k|) * δ ^ Fintype.card J + δ ^ Fintype.card I) :=
      Finset.sum_le_sum (fun k _ => hpoint k)
    _ = (∑ k : K, ∏ i, |a i k|) * δ ^ Fintype.card J + Fintype.card K * δ ^ Fintype.card I := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hholder (pow_nonneg hδ _)) le_rfl

end BinaryAdjacencyRank
