module

public import BinaryAdjacencyRank.RealTransferFrame
public import BinaryAdjacencyRank.IntegerRoundingResidual

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- One linearly sized family of balanced integer sign directions gives
bounded dense coefficients and a bounded integer zero-sum residual for
every bounded zero-sum integer target, uniformly after the family is fixed. -/
theorem exists_uniform_integer_transfer_frame :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℤ),
        t ≤ J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          let K := ⌈M / (c * Real.sqrt (t : ℝ))⌉₊
          let H := ⌈Real.sqrt (4 * (J : ℝ) * Real.log (4 * (t : ℝ) + 4))⌉₊
          (J : ℝ) * K ≤ (C / c) * M * Real.sqrt (t : ℝ) + C * t ∧
          ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
            ∃ (z : Fin J → ℤ) (e : Fin t → ℤ),
              (∀ j, |(z j : ℝ)| ≤ (K : ℝ)) ∧ (∑ i, e i) = 0 ∧
              (∀ i, |(e i : ℝ)| ≤ (H : ℝ)) ∧
              ∀ i, u i = (∑ j, z j * v j i) + e i := by
  classical
  obtain ⟨C, c, hC, hc, hframe⟩ := exists_uniform_real_transfer_frame
  refine ⟨C, c, hC, hc, ?_⟩
  intro t ht htpos
  obtain ⟨J, v, hJlarge, hJsize, hsign, hbalance, hreal⟩ := hframe t ht htpos
  let V : Fin J → Fin t → ℤ := fun j i => if v j i = 1 then 1 else -1
  have hVsign (j : Fin J) (i : Fin t) : V j i = 1 ∨ V j i = -1 := by
    dsimp [V]
    split_ifs <;> simp
  have hcast (j : Fin J) (i : Fin t) : (V j i : ℝ) = v j i := by
    rcases hsign j i with h | h
    · simp [V, h]
    · have hne : v j i ≠ 1 := by rw [h]; norm_num
      change ((if v j i = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) = v j i
      rw [if_neg hne, h]
      norm_num
  have hVbalance (j : Fin J) : (∑ i, V j i) = 0 := by
    have hh : (∑ i, (V j i : ℝ)) = 0 := by simp_rw [hcast]; exact hbalance j
    exact_mod_cast hh
  have hVbound (j : Fin J) (i : Fin t) : |(V j i : ℝ)| ≤ 1 := by
    rcases hVsign j i with h | h <;> rw [h] <;> norm_num
  refine ⟨J, V, hJlarge, hJsize, hVsign, hVbalance, ?_⟩
  intro M hM
  dsimp only
  obtain ⟨hcap, hrepr⟩ := hreal M hM
  refine ⟨hcap, ?_⟩
  intro u hzero hbound
  have hzeroR : (∑ i, (u i : ℝ)) = 0 := by exact_mod_cast hzero
  obtain ⟨a, ha, hrep⟩ := hrepr (fun i => (u i : ℝ)) hzeroR hbound
  have hJ : 0 < J := lt_of_lt_of_le htpos hJlarge
  have hrepV : ∀ i, (∑ j, a j * (V j i : ℝ)) = (u i : ℝ) := by
    intro i
    simpa only [hcast] using hrep i
  exact exists_bounded_integer_transfer_residual J t
    ⌈M / (c * Real.sqrt (t : ℝ))⌉₊ hJ V hVbalance hVbound u hzero a ha hrepV

end BinaryAdjacencyRank
