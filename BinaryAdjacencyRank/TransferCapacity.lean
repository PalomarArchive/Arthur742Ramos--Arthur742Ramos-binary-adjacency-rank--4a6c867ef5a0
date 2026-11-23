module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The integer capacity ceil(M/(c sqrt(t))) gives the required support
radius once the balanced frame has at least t directions. -/
theorem balanced_transfer_capacity (t J : ℕ) (ht : 0 < t) (hJ : t ≤ J)
    (c M : ℝ) (hc : 0 < c) (hM : 0 ≤ M) :
    let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
    M * Real.sqrt (t : ℝ) ≤ (K : ℝ) * c * J ∧
      (K : ℝ) ≤ M / (c * Real.sqrt (t : ℝ)) + 1 := by
  let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hroot : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htR
  have hden : 0 < c * Real.sqrt (t : ℝ) := mul_pos hc hroot
  have hKlower : M / (c * Real.sqrt (t : ℝ)) ≤ (K : ℝ) := Nat.le_ceil _
  have hMlower := (div_le_iff₀ hden).mp hKlower
  have hJcast : (t : ℝ) ≤ J := by exact_mod_cast hJ
  constructor
  · calc
      _ ≤ ((K : ℝ) * (c * Real.sqrt (t : ℝ))) * Real.sqrt (t : ℝ) :=
        mul_le_mul_of_nonneg_right hMlower hroot.le
      _ = ((K : ℝ) * c) * (Real.sqrt (t : ℝ)) ^ 2 := by ring
      _ = ((K : ℝ) * c) * t := by rw [Real.sq_sqrt htR.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left hJcast (by positivity)
  · exact (Nat.ceil_lt_add_one (div_nonneg hM hden.le)).le

/-- The total capacity of the dense frame directions has the source's
M sqrt(t) scale, with the integer-rounding additive cost retained. -/
theorem balanced_transfer_total_capacity (t J : ℕ) (ht : 0 < t)
    (C c M : ℝ) (hC : 0 ≤ C) (hc : 0 < c) (hM : 0 ≤ M)
    (hJ : (J : ℝ) ≤ C * t) :
    (J : ℝ) * (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) ≤
      (C / c) * M * Real.sqrt (t : ℝ) + C * t := by
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hroot : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htR
  have hden : 0 < c * Real.sqrt (t : ℝ) := mul_pos hc hroot
  have hK : (⌈M / (c * Real.sqrt (t : ℝ))⌉₊ : ℝ) ≤ M / (c * Real.sqrt (t : ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hM hden.le)).le
  have hdiv : (t : ℝ) / Real.sqrt (t : ℝ) = Real.sqrt (t : ℝ) := by
    apply (div_eq_iff hroot.ne').mpr
    nlinarith only [Real.sq_sqrt htR.le]
  calc
    _ ≤ (C * t) * (M / (c * Real.sqrt (t : ℝ)) + 1) :=
      mul_le_mul hJ hK (by positivity) (by positivity)
    _ = (C / c) * M * ((t : ℝ) / Real.sqrt (t : ℝ)) + C * t := by
      field_simp
    _ = _ := by rw [hdiv]

end BinaryAdjacencyRank
