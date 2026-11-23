module

public import BinaryAdjacencyRank.WeightedSubspaceConcentration

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The logarithmic flattening inequality with all polynomial losses left
explicit. A uniform subspace-mass bound rules out the concentrated subspace
produced by weighted binary BSG/PFR unless the norm quotient is large. -/
theorem weighted_flattening_log_bound {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E]
    (μ : E → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (lam b : ℝ) (hlam : 0 ≤ lam)
    (hcoset : ∀ H : Submodule (ZMod 2) E,
      (∑ x : E, if x ∈ H then μ x else 0) ≤
        Real.exp (b - lam * (Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H : ℕ)))
    (K : ℝ) (hK : 1 ≤ K)
    (hlarge : (∑ x : E, μ x ^ 2) / K ≤ ∑ x : E, countingConvolution μ μ x ^ 2) :
    let A := ∑ x : E, μ x ^ 2
    let t := 100 * K
    let Q := 10 * K * t ^ 7
    let R := (2 : ℝ) ^ 14 * Q ^ 6
    lam * Real.log ((Fintype.card E : ℝ) * A) ≤
      Real.log 2 * (b + Real.log (320 * K * Q * R ^ 12 * t ^ 3)) +
        lam * Real.log (4 * R ^ 12 * t) := by
  let A := ∑ x : E, μ x ^ 2
  let t := 100 * K
  let Q := 10 * K * t ^ 7
  let R := (2 : ℝ) ^ 14 * Q ^ 6
  let D := 320 * K * Q * R ^ 12 * t ^ 3
  let C := 4 * R ^ 12 * t
  have hA : 0 < A := probability_squared_norm_pos μ hmass
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have ht : 0 < t := by dsimp [t]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨H, hmassH, hcardH⟩ := weighted_subspace_concentration μ hμ hmass K hK hlarge
  let j := Module.finrank (ZMod 2) E - Module.finrank (ZMod 2) H
  have hdim : Module.finrank (ZMod 2) H ≤ Module.finrank (ZMod 2) E := Submodule.finrank_le H
  have hHcard : (Nat.card H : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) H := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    norm_cast
  have hHpos : (0 : ℝ) < Nat.card H := by rw [hHcard]; positivity
  have hEpos : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hlogH : Real.log (Nat.card H : ℝ) = (Module.finrank (ZMod 2) H : ℝ) * Real.log 2 := by
    rw [hHcard, Real.log_pow]
  have hlogE : Real.log (Fintype.card E : ℝ) = (Module.finrank (ZMod 2) E : ℝ) * Real.log 2 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_pow]
  have hdimlog : Real.log (Fintype.card E : ℝ) - Real.log (Nat.card H : ℝ) = (j : ℝ) * Real.log 2 := by
    rw [hlogH, hlogE]
    dsimp [j]
    rw [Nat.cast_sub hdim]
    ring
  have hmasslog := Real.log_le_log (by positivity : (0 : ℝ) < 1 / D) (hmassH.trans (hcoset H))
  change Real.log (1 / D) ≤ Real.log (Real.exp (b - lam * j)) at hmasslog
  simp only [one_div, Real.log_inv, Real.log_exp] at hmasslog
  have hdimBound : lam * (j : ℝ) ≤ b + Real.log D := by linarith only [hmasslog]
  have hsize := Real.log_le_log hHpos hcardH
  change Real.log (Nat.card H : ℝ) ≤ Real.log (C / A) at hsize
  rw [Real.log_div hC.ne' hA.ne'] at hsize
  have henergy : Real.log ((Fintype.card E : ℝ) * A) ≤ (j : ℝ) * Real.log 2 + Real.log C := by
    rw [Real.log_mul hEpos.ne' hA.ne']
    linarith only [hsize, hdimlog]
  have he := mul_le_mul_of_nonneg_left henergy hlam
  have hc := mul_le_mul_of_nonneg_left hdimBound hlog2.le
  change lam * Real.log ((Fintype.card E : ℝ) * A) ≤
    Real.log 2 * (b + Real.log D) + lam * Real.log C
  nlinarith only [he, hc]

end BinaryAdjacencyRank
