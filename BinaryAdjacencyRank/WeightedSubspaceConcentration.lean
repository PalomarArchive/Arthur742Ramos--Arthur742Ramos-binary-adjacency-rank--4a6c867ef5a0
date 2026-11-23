module

public import BinaryAdjacencyRank.WeightBandSize
public import BinaryAdjacencyRank.CountingEnergyBSG

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Exact cancellation of the retained band's weight and size losses. -/
theorem weighted_mass_loss_identity (A t K Q R : ℝ) (hA : 0 < A) (ht : 0 < t)
    (hK : 0 < K) (hQ : 0 < Q) (hR : 0 < R) :
    1 / (320 * K * Q * R ^ 12 * t ^ 3) =
      (A / t) * ((1 / (10 * K * A * t ^ 2)) / (32 * Q * R ^ 12)) := by
  field_simp [hA.ne', ht.ne', hK.ne', hQ.ne', hR.ne']
  ring

/-- Weighted binary BSG/PFR concentration with explicit polynomial losses.
A probability weight whose convolution retains squared norm has polynomial
mass in a subspace of polynomial size relative to its inverse squared norm.
This is proved from the middle-band truncation and the upstream set BSG/PFR
theorems, rather than assumed as a weighted theorem. -/
theorem weighted_small_span_subset {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    ∃ B : Finset E, B.Nonempty ∧
      1 / (320 * K * Q * R ^ 12 * t ^ 3) ≤ ∑ x ∈ B, μ x ∧
      (Nat.card (Submodule.span (ZMod 2) (B : Set E)) : ℝ) ≤ 4 * R ^ 12 * t / A := by
  let A := ∑ x : E, μ x ^ 2
  let t := 100 * K
  let Q := 10 * K * t ^ 7
  let R := (2 : ℝ) ^ 14 * Q ^ 6
  have hA : 0 < A := probability_squared_norm_pos μ hmass
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ht : 0 < t := by dsimp [t]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨S, hS, hband, hmassS, hmid, henergy⟩ :=
    exists_weight_band_with_counting_energy μ hμ hmass K hK hlarge
  have hSupper : (S.card : ℝ) ≤ t / A := by
    rw [div_mul_eq_mul_div] at hmassS
    have hh := (div_le_one ht).mp hmassS
    apply (le_div_iff₀ hA).mpr
    nlinarith only [hh]
  have hSlower : 1 / (10 * K * A * t ^ 2) ≤ (S.card : ℝ) :=
    weight_band_card_lower μ S A t K hμ hmass hA ht hKpos (fun x hx => (hband x hx).2) hmid
  obtain ⟨T, hTS, hT, hTlarge, hTdouble⟩ := bsg_subset_of_counting_energy S hS Q hQ henergy
  have hR₁ : 1 ≤ R := by
    have hcard : (T.card : ℝ) ≤ (T + T).card := by exact_mod_cast Finset.card_le_card_add_left hT
    have hpos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
    change (T + T).card ≤ R * (T.card : ℝ) at hTdouble
    nlinarith only [hcard, hpos, hTdouble]
  obtain ⟨B, hBT, hBlarge, hBspan⟩ := pfr_small_span_subset T hT R hR₁ hTdouble
  have hBS : B ⊆ S := hBT.trans hTS
  have hBcount : (S.card : ℝ) / (32 * Q * R ^ 12) ≤ (B.card : ℝ) := by
    calc
      _ = ((S.card : ℝ) / (16 * Q)) / (2 * R ^ 12) := by field_simp; ring
      _ ≤ (T.card : ℝ) / (2 * R ^ 12) := div_le_div_of_nonneg_right hTlarge (by positivity)
      _ ≤ _ := hBlarge
  have hBlower : (1 / (10 * K * A * t ^ 2)) / (32 * Q * R ^ 12) ≤ (B.card : ℝ) :=
    (div_le_div_of_nonneg_right hSlower (by positivity)).trans hBcount
  have hB : B.Nonempty := Finset.card_pos.mp (by
    have hp : (0 : ℝ) < B.card := (by positivity :
      (0 : ℝ) < (1 / (10 * K * A * t ^ 2)) / (32 * Q * R ^ 12)).trans_le hBlower
    exact_mod_cast hp)
  refine ⟨B, hB, ?_, ?_⟩
  · have hmin : (A / t) * (B.card : ℝ) ≤ ∑ x ∈ B, μ x := by
      simpa only [A, t, Finset.sum_const, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum (fun x hx => (hband x (hBS hx)).1)
    calc
      _ = (A / t) * ((1 / (10 * K * A * t ^ 2)) / (32 * Q * R ^ 12)) := by
        exact weighted_mass_loss_identity A t K Q R hA ht hKpos hQ hR
      _ ≤ (A / t) * (B.card : ℝ) := mul_le_mul_of_nonneg_left hBlower (div_nonneg hA.le ht.le)
      _ ≤ _ := hmin
  · calc
      _ ≤ 4 * R ^ 12 * (B.card : ℝ) := hBspan
      _ ≤ 4 * R ^ 12 * (S.card : ℝ) := mul_le_mul_of_nonneg_left
        (by exact_mod_cast Finset.card_le_card hBS) (by positivity)
      _ ≤ 4 * R ^ 12 * (t / A) := mul_le_mul_of_nonneg_left hSupper (by positivity)
      _ = _ := by ring

/-- The explicit weighted BSG/PFR conclusion as concentration on an
actual binary subspace, with physical mass and subspace cardinality. -/
theorem weighted_subspace_concentration {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    ∃ H : Submodule (ZMod 2) E,
      1 / (320 * K * Q * R ^ 12 * t ^ 3) ≤ (∑ x : E, if x ∈ H then μ x else 0) ∧
      (Nat.card H : ℝ) ≤ 4 * R ^ 12 * t / A := by
  obtain ⟨B, hB, hmassB, hcardB⟩ := weighted_small_span_subset μ hμ hmass K hK hlarge
  refine ⟨Submodule.span (ZMod 2) (B : Set E), ?_, hcardB⟩
  apply hmassB.trans
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Submodule.subset_span hx⟩
  · intro x hx hnot
    exact hμ x

end BinaryAdjacencyRank
