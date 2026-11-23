module

public import BinaryAdjacencyRank.BinaryCharacters
public import BinaryAdjacencyRank.DyadicBins

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Expanding the square converts ordered sums of rows to a nonnegative
second moment. Both occurrences of a repeated row remain physical positions. -/
theorem binary_pair_sum_second_moment {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F) :
    (∑ p ∈ A ×ˢ A, ∑ y ∈ Y, binarySign (B (p.1 + p.2) y)) =
      ∑ y ∈ Y, (∑ a ∈ A, binarySign (B a y)) ^ 2 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [Finset.sum_product' A A (fun x z => binarySign (B (x + z) y))]
  simp only [map_add, LinearMap.add_apply, binarySign_add, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => mul_comm _ _))

/-- Squaring a possibly negative global bias produces a positive density of
ordered pairs whose sum has positive bias at least ε²/2. -/
theorem many_positive_bias_pairs {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hY : Y.Nonempty) (ε : ℝ) (hε : 0 ≤ ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ε ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤
      (((A ×ˢ A).filter (fun p => ε ^ 2 / 2 * Y.card ≤
        ∑ y ∈ Y, binarySign (B (p.1 + p.2) y))).card : ℝ) := by
  let R := fun s => ∑ y ∈ Y, binarySign (B s y)
  let δ := ε ^ 2 / 2
  let P := A ×ˢ A
  let Q := P.filter (fun p => δ * Y.card ≤ R (p.1 + p.2))
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Y
    (fun _ => (1 : ℝ)) (fun y => ∑ a ∈ A, binarySign (B a y))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcauchy
  have hsquare : (ε * A.card * Y.card) ^ 2 ≤
      (∑ y ∈ Y, ∑ a ∈ A, binarySign (B a y)) ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ ε * A.card * Y.card) (abs_nonneg _)).mpr hbias
    rw [sq_abs, Finset.sum_comm] at h
    exact h
  have hmoment := binary_pair_sum_second_moment B A Y
  have hR (s : E) : R s ≤ (Y.card : ℝ) := by
    calc
      _ ≤ ∑ _ ∈ Y, (1 : ℝ) := Finset.sum_le_sum (fun y _ => by
        unfold binarySign
        split_ifs <;> norm_num)
      _ = _ := by simp
  have hpoint (p : E × E) (hpP : p ∈ P) : R (p.1 + p.2) ≤
      (if p ∈ Q then (Y.card : ℝ) else 0) + δ * Y.card := by
    by_cases hp : p ∈ Q
    · simp only [hp, ite_true]
      exact (hR _).trans (le_add_of_nonneg_right (by dsimp [δ]; positivity))
    · have hgood : ¬δ * Y.card ≤ R (p.1 + p.2) :=
        fun h => hp (Finset.mem_filter.mpr ⟨hpP, h⟩)
      simpa only [hp, ite_false, zero_add] using (lt_of_not_ge hgood).le
  have hupper : (∑ p ∈ P, R (p.1 + p.2)) ≤
      (Q.card : ℝ) * Y.card + δ * Y.card * (A.card : ℝ) ^ 2 := by
    calc
      _ ≤ ∑ p ∈ P, ((if p ∈ Q then (Y.card : ℝ) else 0) + δ * Y.card) :=
        Finset.sum_le_sum (fun p hp => hpoint p hp)
      _ = _ := by
        have hsub : P ∩ Q = Q := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hsub,
          Finset.sum_const, nsmul_eq_mul, Finset.card_product, P]
        push_cast
        ring
  change δ * (A.card : ℝ) ^ 2 ≤ (Q.card : ℝ)
  change (∑ p ∈ P, R (p.1 + p.2)) = _ at hmoment
  rw [← hmoment] at hcauchy
  have htotal := hsquare.trans hcauchy
  have hscaled : (Y.card : ℝ) ^ 2 * (δ * (A.card : ℝ) ^ 2) ≤
      (Y.card : ℝ) ^ 2 * Q.card := by
    dsimp [δ] at *
    nlinarith [mul_le_mul_of_nonneg_left hupper hYpos.le]
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hYpos)).mp hscaled

/-- One forward step of the approximate-duality construction. The selected
sums have uniform dyadic multiplicity and positive bias, and retain an
explicit fraction of the ordered pairs from the previous row set. -/
theorem exists_biased_dyadic_step {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (n : ℕ) (hcard : A.card ≤ 2 ^ n)
    (ε : ℝ) (hε : 0 < ε)
    (hbias : ε * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ∃ (j : ℕ) (T : Finset E), j ≤ n ∧
      T ⊆ (A ×ˢ A).image (fun p => p.1 + p.2) ∧ T.Nonempty ∧
      (∀ s ∈ T, 2 ^ j ≤ sumRepresentationCount A s ∧
        sumRepresentationCount A s < 2 ^ (j + 1)) ∧
      (∀ s ∈ T, ε ^ 2 / 2 * Y.card ≤ ∑ y ∈ Y, binarySign (B s y)) ∧
      ε ^ 2 / 2 * (A.card : ℝ) ^ 2 ≤ (n + 1 : ℝ) *
        ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ T)).card := by
  let S := ((A ×ˢ A).image (fun p => p.1 + p.2)).filter
    (fun s => ε ^ 2 / 2 * Y.card ≤ ∑ y ∈ Y, binarySign (B s y))
  have hcount := many_positive_bias_pairs B A Y hY ε hε.le hbias
  have heq : (A ×ˢ A).filter (fun p => ε ^ 2 / 2 * Y.card ≤
      ∑ y ∈ Y, binarySign (B (p.1 + p.2) y)) =
      (A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S) := by
    ext p
    simp only [Finset.mem_filter, S]
    constructor
    · rintro ⟨hp, hb⟩
      exact ⟨hp, Finset.mem_image.mpr ⟨p, hp, rfl⟩, hb⟩
    · rintro ⟨hp, _, hb⟩
      exact ⟨hp, hb⟩
  rw [heq] at hcount
  have hP : ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < ε ^ 2 / 2 * (A.card : ℝ) ^ 2 := by
      have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
      positivity
    exact_mod_cast hpos.trans_le hcount
  obtain ⟨j, T, hj, hTS, hT, hrep, hpairs, _⟩ :=
    exists_sum_representation_bin A S n hcard hP
  refine ⟨j, T, hj, hTS.trans (Finset.filter_subset _ _), hT, hrep, ?_, ?_⟩
  · intro s hs
    exact (Finset.mem_filter.mp (hTS hs)).2
  · have hpairsR : (((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).card : ℝ) ≤
        (n + 1 : ℝ) * ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ T)).card := by
      exact_mod_cast hpairs
    exact hcount.trans hpairsR

end BinaryAdjacencyRank
