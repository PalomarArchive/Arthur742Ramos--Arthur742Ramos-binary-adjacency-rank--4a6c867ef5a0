module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A bounded nonnegative score with mean at least ηM has at least η/2 of
its positions above ηM/2. This uses the weaker linear bound, valid uniformly
without requiring a strict threshold or excluding scores equal to the cutoff. -/
theorem half_mean_superlevel_card {V : Type*} (A : Finset V) (f : V → ℝ)
    (M η : ℝ) (hM : 0 < M) (hη : 0 ≤ η)
    (hbound : ∀ a ∈ A, f a ≤ M) (hmean : η * A.card * M ≤ ∑ a ∈ A, f a) :
    η / 2 * A.card ≤ ((A.filter (fun a => η / 2 * M ≤ f a)).card : ℝ) := by
  let S := A.filter (fun a => η / 2 * M ≤ f a)
  have hpoint (a : V) (ha : a ∈ A) :
      f a ≤ (if a ∈ S then M else 0) + η / 2 * M := by
    by_cases hs : a ∈ S
    · simp only [hs, ite_true]
      exact (hbound a ha).trans (le_add_of_nonneg_right (by positivity))
    · have hnot : ¬η / 2 * M ≤ f a := fun h => hs (Finset.mem_filter.mpr ⟨ha, h⟩)
      simpa only [hs, ite_false, zero_add] using (lt_of_not_ge hnot).le
  have hupper : ∑ a ∈ A, f a ≤ (S.card : ℝ) * M + η / 2 * M * A.card := by
    calc
      _ ≤ ∑ a ∈ A, ((if a ∈ S then M else 0) + η / 2 * M) := Finset.sum_le_sum hpoint
      _ = _ := by
        have hAS : A ∩ S = S := Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
        simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hAS,
          Finset.sum_const, nsmul_eq_mul]
        ring
  have hscaled : M * (η / 2 * A.card) ≤ M * S.card := by linarith [hmean.trans hupper]
  exact (mul_le_mul_iff_right₀ hM).mp hscaled

/-- A global absolute bilinear bias supplies a nonempty spectral subset of
rows with at least η/2 of the original rows and pointwise bias at least η/2. -/
theorem exists_many_biased_rows {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (Y : Finset F)
    (hA : A.Nonempty) (hY : Y.Nonempty) (η : ℝ) (hη : 0 < η)
    (hbias : η * A.card * Y.card ≤ |∑ a ∈ A, ∑ y ∈ Y, binarySign (B a y)|) :
    ∃ S : Finset E, S ⊆ A ∧ S.Nonempty ∧
      η / 2 * A.card ≤ (S.card : ℝ) ∧
      ∀ a ∈ S, η / 2 * Y.card ≤ |∑ y ∈ Y, binarySign (B a y)| := by
  let R := fun a => |∑ y ∈ Y, binarySign (B a y)|
  have hbound (a : E) (_ : a ∈ A) : R a ≤ (Y.card : ℝ) := by
    calc
      _ ≤ ∑ y ∈ Y, |binarySign (B a y)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        have habs (z : ZMod 2) : |binarySign z| = 1 := by
          unfold binarySign
          split_ifs <;> norm_num
        simp only [habs, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hmean : η * A.card * Y.card ≤ ∑ a ∈ A, R a :=
    hbias.trans (Finset.abs_sum_le_sum_abs _ _)
  have hYpos : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hcard := half_mean_superlevel_card A R (Y.card : ℝ) η hYpos hη.le hbound hmean
  let S := A.filter (fun a => η / 2 * Y.card ≤ R a)
  have hS : S.Nonempty := by
    apply Finset.card_pos.mp
    have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hpos : 0 < η / 2 * (A.card : ℝ) := by positivity
    exact_mod_cast hpos.trans_le hcard
  exact ⟨S, Finset.filter_subset _ _, hS, hcard, fun a ha => (Finset.mem_filter.mp ha).2⟩

/-- A pointwise absolute lower bound becomes a global absolute lower bound
on a common-sign half. This applies to scores on physical vertices as well as
to distinct-label sets. -/
theorem exists_half_same_sign_sum {V : Type*} (A : Finset V) (hA : A.Nonempty)
    (r : V → ℝ) (m : ℝ) (hspec : ∀ a ∈ A, m ≤ |r a|) :
    ∃ S : Finset V, S ⊆ A ∧ S.Nonempty ∧ A.card ≤ 2 * S.card ∧
      m * S.card ≤ |∑ a ∈ S, r a| := by
  let P := A.filter (fun a => 0 ≤ r a)
  let N := A.filter (fun a => ¬0 ≤ r a)
  have htotal : P.card + N.card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (p := fun a => 0 ≤ r a)
  by_cases hP : A.card ≤ 2 * P.card
  · have hPnonempty : P.Nonempty := by
      apply Finset.card_pos.mp
      have := hA.card_pos
      omega
    refine ⟨P, Finset.filter_subset _ _, hPnonempty, hP, ?_⟩
    calc
      _ = ∑ _ ∈ P, m := by simp [mul_comm]
      _ ≤ ∑ a ∈ P, r a := Finset.sum_le_sum (fun a ha => by
        obtain ⟨haA, hRa⟩ := Finset.mem_filter.mp ha
        simpa only [abs_of_nonneg hRa] using hspec a haA)
      _ ≤ _ := le_abs_self _
  · have hN : A.card ≤ 2 * N.card := by omega
    have hNnonempty : N.Nonempty := by
      apply Finset.card_pos.mp
      have := hA.card_pos
      omega
    refine ⟨N, Finset.filter_subset _ _, hNnonempty, hN, ?_⟩
    calc
      _ = ∑ _ ∈ N, m := by simp [mul_comm]
      _ ≤ ∑ a ∈ N, -r a := Finset.sum_le_sum (fun a ha => by
        obtain ⟨haA, hRa⟩ := Finset.mem_filter.mp ha
        simpa only [abs_of_neg (lt_of_not_ge hRa)] using hspec a haA)
      _ = -(∑ a ∈ N, r a) := by rw [Finset.sum_neg_distrib]
      _ ≤ _ := neg_le_abs _

end BinaryAdjacencyRank
