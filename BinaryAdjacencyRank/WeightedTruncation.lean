module

public import BinaryAdjacencyRank.ConvolutionEnergy

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Restricting a nonnegative probability weight cannot increase its mass. -/
theorem restricted_weight_mass_le_one {E : Type*} [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (p : E → Prop) [DecidablePred p] :
    (∑ x : E, if p x then μ x else 0) ≤ 1 := by
  rw [← hmass]
  exact Finset.sum_le_sum (fun x _ => by split_ifs <;> first | exact le_rfl | exact hμ x)

/-- A light cutoff has small squared norm in terms of its height. -/
theorem light_weight_squared_norm_le {E : Type*} [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (L : ℝ) (hL : 0 ≤ L) :
    (∑ x : E, (if μ x < L then μ x else 0) ^ 2) ≤ L := by
  calc
    _ ≤ ∑ x : E, L * μ x := by
      apply Finset.sum_le_sum
      intro x hx
      split_ifs with h
      · nlinarith only [h, hμ x]
      · simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg hL (hμ x)
    _ = L := by rw [← Finset.mul_sum, hmass, mul_one]

/-- A heavy cutoff has small mass by the counting squared-norm bound. -/
theorem heavy_weight_mass_le {E : Type*} [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (U : ℝ) (hU : 0 < U) :
    (∑ x : E, if U < μ x then μ x else 0) ≤ (∑ x : E, μ x ^ 2) / U := by
  apply (le_div_iff₀ hU).mpr
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  split_ifs with h
  · nlinarith only [h, hμ x]
  · simp only [zero_mul]; exact sq_nonneg _

/-- Light, middle and heavy cutoffs form an exact decomposition. -/
theorem weight_band_decomposition (u L U : ℝ) (hLU : L ≤ U) :
    u = (if u < L then u else 0) + (if L ≤ u ∧ u ≤ U then u else 0) +
      (if U < u then u else 0) := by
  split_ifs <;> simp_all <;> linarith

/-- A finite five-term square bound, avoiding any square-root convention. -/
theorem sq_add_five_le (a b c d e : ℝ) :
    (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
    ![a, b, c, d, e] (fun _ => (1 : ℝ))
  norm_num [Fin.sum_univ_succ] at h
  nlinarith only [h]

/-- Exact five-term expansion used to retain only the middle-weight band. -/
theorem countingConvolution_band_expansion {E : Type*} [AddCommGroup E] [Fintype E]
    (μ α β γ : E → ℝ) (h : ∀ x, μ x = α x + β x + γ x) (x : E) :
    countingConvolution μ μ x = countingConvolution α μ x + countingConvolution β α x +
      countingConvolution β β x + countingConvolution β γ x + countingConvolution γ μ x := by
  simp only [countingConvolution, h, add_mul, mul_add, Finset.sum_add_distrib]
  ring

/-- Counting convolution by a subprobability weight contracts the squared norm. -/
theorem countingConvolution_squared_norm_le_subprobability {E : Type*}
    [AddCommGroup E] [Fintype E] (μ ν : E → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (hmass : ∑ x, ν x ≤ 1) :
    (∑ x : E, countingConvolution μ ν x ^ 2) ≤ ∑ x : E, μ x ^ 2 := by
  have hs : 0 ≤ ∑ x : E, ν x := Finset.sum_nonneg (fun x _ => hν x)
  have hsq : (∑ x : E, ν x) ^ 2 ≤ 1 := by nlinarith only [hs, hmass]
  exact (countingConvolution_squared_norm_le_mass μ ν hν).trans
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hsq
      (Finset.sum_nonneg (fun x _ => sq_nonneg (μ x)))))

/-- A nonnegative subweight has no greater squared norm. -/
theorem subweight_squared_norm_le {E : Type*} [Fintype E]
    (μ ν : E → ℝ) (hν : ∀ x, 0 ≤ ν x) (hle : ∀ x, ν x ≤ μ x) :
    (∑ x : E, ν x ^ 2) ≤ ∑ x : E, μ x ^ 2 := by
  exact Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (hν x) (hle x) 2)

/-- The energy of a five-term convolution decomposition is bounded by the
sum of its five squared norms, with the exact factor five. -/
theorem countingConvolution_band_squared_norm_le {E : Type*} [AddCommGroup E] [Fintype E]
    (μ α β γ : E → ℝ) (h : ∀ x, μ x = α x + β x + γ x) :
    (∑ x : E, countingConvolution μ μ x ^ 2) ≤
      5 * ((∑ x : E, countingConvolution α μ x ^ 2) +
        (∑ x : E, countingConvolution β α x ^ 2) +
        (∑ x : E, countingConvolution β β x ^ 2) +
        (∑ x : E, countingConvolution β γ x ^ 2) +
        (∑ x : E, countingConvolution γ μ x ^ 2)) := by
  calc
    _ ≤ ∑ x : E, 5 * (countingConvolution α μ x ^ 2 + countingConvolution β α x ^ 2 +
        countingConvolution β β x ^ 2 + countingConvolution β γ x ^ 2 + countingConvolution γ μ x ^ 2) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [countingConvolution_band_expansion μ α β γ h]
      exact sq_add_five_le _ _ _ _ _
    _ = _ := by rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib]

/-- The middle band retains a polynomial fraction of convolution energy
once the light squared norm and heavy mass have been cut off. -/
theorem middle_band_convolution_energy {E : Type*} [AddCommGroup E] [Fintype E]
    (μ α β γ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hα : ∀ x, 0 ≤ α x)
    (hβ : ∀ x, 0 ≤ β x) (hγ : ∀ x, 0 ≤ γ x) (hmass : ∑ x, μ x = 1)
    (hdecomp : ∀ x, μ x = α x + β x + γ x) (K : ℝ) (hK : 1 ≤ K)
    (hαsmall : (∑ x : E, α x ^ 2) ≤ (∑ x : E, μ x ^ 2) / (100 * K))
    (hγsmall : (∑ x : E, γ x) ≤ 1 / (100 * K))
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    (∑ x : E, μ x ^ 2) / (10 * K) ≤ ∑ x : E, countingConvolution β β x ^ 2 := by
  let A := ∑ x : E, μ x ^ 2
  let t := 100 * K
  have hA : 0 ≤ A := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ht : 0 < t := by dsimp [t]; positivity
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith only [hK]
  have hβμ (x : E) : β x ≤ μ x := by
    have hh := hdecomp x
    linarith only [hh, hα x, hγ x]
  have hβmass : ∑ x, β x ≤ 1 := by
    rw [← hmass]
    exact Finset.sum_le_sum (fun x _ => hβμ x)
  have hβsq : (∑ x : E, β x ^ 2) ≤ A := subweight_squared_norm_le μ β hβ hβμ
  have he₀ : (∑ x : E, countingConvolution α μ x ^ 2) ≤ A / t :=
    (countingConvolution_squared_norm_le α μ hμ hmass).trans hαsmall
  have he₁ : (∑ x : E, countingConvolution β α x ^ 2) ≤ A / t := by
    rw [countingConvolution_comm β α]
    exact (countingConvolution_squared_norm_le_subprobability α β hβ hβmass).trans hαsmall
  have hγsq : (∑ x : E, γ x) ^ 2 ≤ 1 / t ^ 2 := by
    have hs : 0 ≤ ∑ x : E, γ x := Finset.sum_nonneg (fun x _ => hγ x)
    have hh := pow_le_pow_left₀ hs hγsmall 2
    simpa only [one_div_pow, one_pow] using hh
  have he₃ : (∑ x : E, countingConvolution β γ x ^ 2) ≤ A / t ^ 2 := by
    calc
      _ ≤ (∑ x : E, γ x) ^ 2 * ∑ x : E, β x ^ 2 :=
        countingConvolution_squared_norm_le_mass β γ hγ
      _ ≤ (1 / t ^ 2) * A := mul_le_mul hγsq hβsq
        (Finset.sum_nonneg (fun x _ => sq_nonneg _)) (by positivity)
      _ = _ := by ring
  have he₄ : (∑ x : E, countingConvolution γ μ x ^ 2) ≤ A / t ^ 2 := by
    rw [countingConvolution_comm γ μ]
    exact (countingConvolution_squared_norm_le_mass μ γ hγ).trans
      (by simpa only [div_eq_mul_inv, mul_comm, one_mul, A] using mul_le_mul_of_nonneg_right hγsq hA)
  have hfive := countingConvolution_band_squared_norm_le μ α β γ hdecomp
  have htail : A / t ^ 2 ≤ A / t := div_le_div_of_nonneg_left hA ht (by nlinarith only [ht₁])
  have hjoined : A / K ≤ 5 * (∑ x : E, countingConvolution β β x ^ 2) + 20 * (A / t) := by
    nlinarith only [hlarge, hfive, he₀, he₁, he₃, he₄, htail]
  have hcalc : 20 * (A / t) = (2 : ℝ) / 10 * (A / K) := by dsimp [t]; ring
  have hgoal : A / (10 * K) = (1 : ℝ) / 10 * (A / K) := by ring
  rw [hcalc] at hjoined
  change A / (10 * K) ≤ _
  rw [hgoal]
  nlinarith only [hjoined, div_nonneg hA hKpos.le]

/-- Explicit middle-band extraction for a nonflattened probability weight.
The retained physical weights are between A/t and At, with t=100K. -/
theorem exists_weight_band_of_large_convolution {E : Type*} [AddCommGroup E] [Fintype E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1) (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    ∃ S : Finset E, S.Nonempty ∧
      (∀ x ∈ S, A / t ≤ μ x ∧ μ x ≤ A * t) ∧
      (A / t) * (S.card : ℝ) ≤ 1 ∧
      A / (10 * K) ≤ ∑ x : E,
        countingConvolution (fun y => if y ∈ S then μ y else 0)
          (fun y => if y ∈ S then μ y else 0) x ^ 2 := by
  let A := ∑ x : E, μ x ^ 2
  let t := 100 * K
  let L := A / t
  let U := A * t
  let α := fun x => if μ x < L then μ x else 0
  let β := fun x => if L ≤ μ x ∧ μ x ≤ U then μ x else 0
  let γ := fun x => if U < μ x then μ x else 0
  let S := Finset.univ.filter (fun x => L ≤ μ x ∧ μ x ≤ U)
  have hA : 0 < A := probability_squared_norm_pos μ hmass
  have ht : 0 < t := by dsimp [t]; linarith only [hK]
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith only [hK]
  have hL : 0 < L := div_pos hA ht
  have hU : 0 < U := mul_pos hA ht
  have hLU : L ≤ U := by
    apply (div_le_iff₀ ht).mpr
    have hh := mul_le_mul_of_nonneg_left (one_le_pow₀ ht₁ (n := 2)) hA.le
    nlinarith only [hh]
  have hα (x : E) : 0 ≤ α x := by dsimp [α]; split_ifs <;> first | exact hμ x | exact le_rfl
  have hβ (x : E) : 0 ≤ β x := by dsimp [β]; split_ifs <;> first | exact hμ x | exact le_rfl
  have hγ (x : E) : 0 ≤ γ x := by dsimp [γ]; split_ifs <;> first | exact hμ x | exact le_rfl
  have hdec (x : E) : μ x = α x + β x + γ x := weight_band_decomposition (μ x) L U hLU
  have hαsmall : (∑ x : E, α x ^ 2) ≤ A / t := light_weight_squared_norm_le μ hμ hmass L hL.le
  have hγsmall : (∑ x : E, γ x) ≤ 1 / t := by
    have h := heavy_weight_mass_le μ hμ U hU
    have hh : A / U = 1 / t := by dsimp [U]; field_simp [hA.ne', ht.ne']
    exact h.trans_eq hh
  have hmid := middle_band_convolution_energy μ α β γ hμ hα hβ hγ hmass hdec K hK
    hαsmall hγsmall hlarge
  have hβeq : β = fun y => if y ∈ S then μ y else 0 := by funext y; simp [β, S]
  rw [hβeq] at hmid
  have hSne : S.Nonempty := by
    by_contra h
    have hs := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hs] at hmid
    have hmid' : A / (10 * K) ≤ 0 := by simpa [countingConvolution] using hmid
    have hp : 0 < A / (10 * K) := div_pos hA (by linarith only [hK])
    linarith only [hp, hmid']
  refine ⟨S, hSne, ?_, ?_, hmid⟩
  · intro x hx
    exact (Finset.mem_filter.mp hx).2
  · have hp (x : E) (hx : x ∈ S) : L ≤ μ x := (Finset.mem_filter.mp hx).2.1
    have hs : L * (S.card : ℝ) ≤ ∑ x ∈ S, μ x := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm] using
        Finset.sum_le_sum (fun x hx => hp x hx)
    have hm : (∑ x ∈ S, μ x) ≤ 1 := by
      rw [← hmass]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun x _ _ => hμ x)
    exact hs.trans hm

end BinaryAdjacencyRank
