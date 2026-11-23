module

public import BinaryAdjacencyRank.WeightedTruncation
public import BinaryAdjacencyRank.ConvolutionSetEnergy

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Numerical cancellation converting band mass and weighted convolution
energy to the raw set-energy ratio. -/
theorem band_counting_energy_ratio (A t K s e : ℝ) (hA : 0 < A) (ht : 0 < t)
    (hK : 0 < K) (hs : 0 ≤ s) (hmass : (A / t) * s ≤ 1)
    (henergy : A / (10 * K) ≤ (A * t) ^ 4 * e) :
    s ^ 3 ≤ (10 * K * t ^ 7) * e := by
  have hs' : A * s ≤ t := by
    rw [div_mul_eq_mul_div] at hmass
    have hh := (div_le_one ht).mp hmass
    exact hh
  have hcube := pow_le_pow_left₀ (mul_nonneg hA.le hs) hs' 3
  have hraw : A ≤ ((A * t) ^ 4 * e) * (10 * K) :=
    (div_le_iff₀ (mul_pos (by norm_num) hK)).mp henergy
  have hcancel : 1 ≤ 10 * K * A ^ 3 * t ^ 4 * e := by
    apply (mul_le_mul_iff_of_pos_left hA).mp
    calc
      A * 1 = A := mul_one _
      _ ≤ _ := hraw
      _ = _ := by ring
  have hm := mul_le_mul_of_nonneg_left hcancel (pow_nonneg ht.le 3)
  apply (mul_le_mul_iff_of_pos_left (pow_pos hA 3)).mp
  calc
    A ^ 3 * s ^ 3 = (A * s) ^ 3 := (mul_pow ..).symm
    _ ≤ t ^ 3 := hcube
    _ ≤ t ^ 3 * (10 * K * A ^ 3 * t ^ 4 * e) := by simpa only [mul_one] using hm
    _ = _ := by ring

/-- A nonflattened probability weight has a finite middle band with
polynomially large raw additive energy. -/
theorem exists_weight_band_with_counting_energy {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    ∃ S : Finset E, S.Nonempty ∧
      (∀ x ∈ S, A / t ≤ μ x ∧ μ x ≤ A * t) ∧
      (A / t) * (S.card : ℝ) ≤ 1 ∧
      A / (10 * K) ≤ ∑ x : E,
        countingConvolution (fun y => if y ∈ S then μ y else 0)
          (fun y => if y ∈ S then μ y else 0) x ^ 2 ∧
      (S.card : ℝ) ^ 3 ≤ (10 * K * t ^ 7) *
        ∑ x : E, (((S ×ˢ S).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2 := by
  let A := ∑ x : E, μ x ^ 2
  let t := 100 * K
  obtain ⟨S, hS, hband, hmassS, henergy⟩ := exists_weight_band_of_large_convolution μ hμ hmass K hK hlarge
  let β := fun x => if x ∈ S then μ x else 0
  have hβ (x : E) : 0 ≤ β x := by dsimp [β]; split_ifs <;> first | exact hμ x | exact le_rfl
  have hupper (x : E) (hx : x ∈ S) : β x ≤ A * t := by simpa only [β, if_pos hx] using (hband x hx).2
  have hsupport (x : E) (hx : x ∉ S) : β x = 0 := by simp only [β, if_neg hx]
  have hA := probability_squared_norm_pos μ hmass
  have ht : 0 < t := by dsimp [t]; linarith only [hK]
  have hset := countingConvolution_squared_norm_le_set_energy β S (A * t) hβ
    (mul_nonneg hA.le ht.le) hupper hsupport
  refine ⟨S, hS, hband, hmassS, henergy, ?_⟩
  exact band_counting_energy_ratio A t K S.card _ hA ht (by linarith only [hK])
    (by positivity) hmassS (henergy.trans hset)

end BinaryAdjacencyRank
