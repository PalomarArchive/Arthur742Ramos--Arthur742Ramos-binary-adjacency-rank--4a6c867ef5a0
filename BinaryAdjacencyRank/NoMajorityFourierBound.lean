module

public import BinaryAdjacencyRank.ManySmallFactors
public import BinaryAdjacencyRank.SpectralCosets

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Without a strict majority coset, every frequency has at least half
of its row factors outside the spectrum. This gives the first numerator
bound in the proof of Lemma 5. -/
theorem no_majority_frequency_product_bound {I B E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (φ : B →ₗ[ZMod 2] E) (S : Finset E)
    (T : Submodule (ZMod 2) B) (hT : ∀ x, φ x ∈ S + S → x ∈ T) (x : I → B)
    (hmajor : ∀ v : B, (Finset.univ.filter (fun i : I => x i - v ∈ T)).card ≤ Fintype.card I / 2)
    (a : I → E → ℝ) (χ : E → ℝ) (δ : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ) :
    |∑ ξ : E, χ ξ * ∏ i, a i (ξ + φ (x i))| ≤
      Fintype.card E * δ ^ (Fintype.card I - Fintype.card I / 2) := by
  have hhit (ξ : E) : (Finset.univ.filter (fun i : I => ξ + φ (x i) ∈ S)).card ≤ Fintype.card I / 2 := by
    let H := Finset.univ.filter (fun i : I => ξ + φ (x i) ∈ S)
    by_cases hH : H.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hH
      have hi₀S := (Finset.mem_filter.mp hi₀).2
      apply le_trans ?_ (hmajor (x i₀))
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, spectral_hits_same_coset φ S T hT ξ (x i) (x i₀)
        (Finset.mem_filter.mp hi).2 hi₀S⟩
    · have hz : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      change H.card ≤ _
      rw [hz]
      exact Nat.zero_le _
  have hpoint (ξ : E) : |χ ξ * ∏ i, a i (ξ + φ (x i))| ≤
      δ ^ (Fintype.card I - Fintype.card I / 2) := by
    let Z := Finset.univ.filter (fun i : I => ξ + φ (x i) ∉ S)
    have hZ : Fintype.card I - Fintype.card I / 2 ≤ Z.card := by
      have hp := (Finset.univ : Finset I).card_filter_add_card_filter_not (fun i => ξ + φ (x i) ∈ S)
      have hh := hhit ξ
      change _ + Z.card = _ at hp
      rw [Finset.card_univ] at hp
      omega
    have hprod := abs_prod_le_pow_of_many_small (fun i => a i (ξ + φ (x i))) Z δ hδ hδ₁
      (fun i => ha i _) (fun i hi => hsmall i _ (Finset.mem_filter.mp hi).2) _ hZ
    rw [abs_mul]
    have hh := mul_le_mul_of_nonneg_right (hχ ξ) (abs_nonneg (∏ i, a i (ξ + φ (x i))))
    have hh' : |χ ξ| * |∏ i, a i (ξ + φ (x i))| ≤ |∏ i, a i (ξ + φ (x i))| := by
      simpa only [one_mul] using hh
    exact hh'.trans hprod
  calc
    _ ≤ ∑ ξ : E, |χ ξ * ∏ i, a i (ξ + φ (x i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ξ : E, δ ^ (Fintype.card I - Fintype.card I / 2) := Finset.sum_le_sum (fun ξ _ => hpoint ξ)
    _ = _ := by simp

end BinaryAdjacencyRank
