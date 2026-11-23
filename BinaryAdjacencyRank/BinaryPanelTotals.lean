module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every remainder below a power of two is a sum of distinct lower powers. -/
theorem exists_binary_remainder_switches (k n : ℕ) (hn : n < 2 ^ k) :
    ∃ b : Fin k → Bool, (∑ i, if b i then 2 ^ (i : ℕ) else 0) = n := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n
    exact ⟨fun i => Fin.elim0 i, by simp⟩
  | succ k ih =>
    by_cases hsmall : n < 2 ^ k
    · obtain ⟨b, hb⟩ := ih n hsmall
      refine ⟨Fin.snoc b false, ?_⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Bool.false_eq_true,
        ↓reduceIte, add_zero]
      exact hb
    · have hrem : n - 2 ^ k < 2 ^ k := by
        rw [pow_succ] at hn
        omega
      obtain ⟨b, hb⟩ := ih (n - 2 ^ k) hrem
      refine ⟨Fin.snoc b true, ?_⟩
      simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, ↓reduceIte,
        Fin.val_castSucc, Fin.val_last, hb]
      omega

/-- A bounded number of top-denomination switches and binary lower
switches realize every nonnegative target in the available interval. -/
theorem exists_binary_panel_total (k m n : ℕ) (hn : n ≤ m * 2 ^ k) :
    ∃ (q : ℕ) (b : Fin k → Bool), q ≤ m ∧
      n = q * 2 ^ k + ∑ i, if b i then 2 ^ (i : ℕ) else 0 := by
  have hp : 0 < 2 ^ k := by positivity
  obtain ⟨b, hb⟩ := exists_binary_remainder_switches k (n % 2 ^ k) (Nat.mod_lt n hp)
  refine ⟨n / 2 ^ k, b, ?_, ?_⟩
  · exact (Nat.div_le_iff_le_mul_add_pred hp).mpr (by nlinarith only [hn])
  · rw [hb]
    simpa [Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div n (2 ^ k)).symm

end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- A signed integer in the capacity interval is a sum of unit switches. -/
theorem exists_bounded_signed_unit_sum (m : ℕ) (q : ℤ) (hq : |q| ≤ (m : ℤ)) :
    ∃ δ : Fin m → ℤ, (∀ i, δ i = -1 ∨ δ i = 0 ∨ δ i = 1) ∧ ∑ i, δ i = q := by
  classical
  have hqa : q.natAbs ≤ m := by
    exact_mod_cast (show (q.natAbs : ℤ) ≤ m by simpa only [Int.natCast_natAbs] using hq)
  obtain ⟨S, _, hS⟩ := Finset.exists_subset_card_eq (show q.natAbs ≤ (Finset.univ : Finset (Fin m)).card by simpa using hqa)
  have hsign : q.sign = -1 ∨ q.sign = 0 ∨ q.sign = 1 := by
    rcases lt_trichotomy q 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · subst q; norm_num
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  refine ⟨fun i => if i ∈ S then q.sign else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs
    · exact hsign
    · exact Or.inr (Or.inl rfl)
  · simp only [← Finset.sum_filter]
    simpa [hS, mul_comm] using Int.sign_mul_natAbs q

/-- Lower binary denominations and repeated top denominations realize
every signed total within the top capacity, with each physical switch in {-1,0,1}. -/
theorem exists_signed_binary_panel_total (k m : ℕ) (z : ℤ)
    (hz : |z| ≤ (m * 2 ^ k : ℕ)) :
    ∃ (a : Fin k → ℤ) (b : Fin m → ℤ),
      (∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1) ∧
      (∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) ∧
      z = (∑ i, a i * (2 : ℤ) ^ (i : ℕ)) + (∑ i, b i) * (2 : ℤ) ^ k := by
  classical
  have hn : z.natAbs ≤ m * 2 ^ k := by
    exact_mod_cast (show (z.natAbs : ℤ) ≤ (m * 2 ^ k : ℕ) by simpa only [Int.natCast_natAbs] using hz)
  obtain ⟨q, d, hq, heq⟩ := exists_binary_panel_total k m z.natAbs hn
  have hsign : |z.sign| ≤ (1 : ℤ) := by
    rcases lt_trichotomy z 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; norm_num
    · subst z; norm_num
    · rw [Int.sign_eq_one_of_pos h]; norm_num
  have hqcap : |z.sign * (q : ℤ)| ≤ (m : ℤ) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ q)]
    calc |z.sign| * q ≤ 1 * q := mul_le_mul_of_nonneg_right hsign (by positivity)
         _ ≤ m := by simpa only [one_mul] using (show (q : ℤ) ≤ m by exact_mod_cast hq)
  obtain ⟨b, hb, hbsum⟩ := exists_bounded_signed_unit_sum m (z.sign * q) hqcap
  let a : Fin k → ℤ := fun i => if d i then z.sign else 0
  have hsign_cases : z.sign = -1 ∨ z.sign = 0 ∨ z.sign = 1 := by
    rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · subst z; norm_num
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  refine ⟨a, b, ?_, hb, ?_⟩
  · intro i
    dsimp [a]
    split_ifs
    · exact hsign_cases
    · exact Or.inr (Or.inl rfl)
  · have heqZ : (z.natAbs : ℤ) = (q : ℤ) * (2 : ℤ) ^ k +
        ∑ i : Fin k, if d i then (2 : ℤ) ^ (i : ℕ) else 0 := by exact_mod_cast heq
    have ha : (∑ i, a i * (2 : ℤ) ^ (i : ℕ)) =
        z.sign * ∑ i : Fin k, if d i then (2 : ℤ) ^ (i : ℕ) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [a]
      split_ifs <;> ring
    rw [ha, hbsum]
    calc
      z = z.sign * (z.natAbs : ℤ) := (Int.sign_mul_natAbs z).symm
      _ = _ := by rw [heqZ]; ring

end BinaryAdjacencyRank
