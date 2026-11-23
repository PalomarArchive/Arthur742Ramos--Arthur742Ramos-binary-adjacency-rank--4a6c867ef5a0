module
public import BinaryAdjacencyRank.UniformBankAtoms
public import Mathlib.Data.Finset.Powerset
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact count of fixed-weight words with prescribed different bits at
two distinct coordinates, expressed as subsets of the coordinate universe. -/
theorem weight_sphere_oriented_disagreement_count {I : Type*} [DecidableEq I]
    (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (k : ℕ) (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (fun x => i ∈ x ∧ j ∉ x)).card =
      (S.card - 2).choose (k - 1) := by
  classical
  have heq : (S.powersetCard k).filter (fun x => i ∈ x ∧ j ∉ x) =
      ((S.erase j).powersetCard k).filter (fun x => ({i} : Finset I) ⊆ x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff,
      Finset.subset_erase]
    tauto
  rw [heq, Finset.card_filter_powersetCard_subset {i} (S.erase j) k
    (by simpa only [Finset.singleton_subset_iff, Finset.mem_erase] using And.intro hij hi)
    (by simpa using hk), Finset.card_erase_of_mem hj, Finset.card_singleton]
  congr 1

/-- The full two-coordinate disagreement count is twice the oriented count. -/
theorem weight_sphere_disagreement_count {I : Type*} [DecidableEq I]
    (S : Finset I) (i j : I) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (k : ℕ) (hk : 1 ≤ k) :
    ((S.powersetCard k).filter (fun x => (i ∈ x ∧ j ∉ x) ∨ (j ∈ x ∧ i ∉ x))).card =
      2 * (S.card - 2).choose (k - 1) := by
  classical
  rw [Finset.filter_or]
  have hd : Disjoint ((S.powersetCard k).filter (fun x => i ∈ x ∧ j ∉ x))
      ((S.powersetCard k).filter (fun x => j ∈ x ∧ i ∉ x)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.1
  rw [Finset.card_union_of_disjoint hd,
    weight_sphere_oriented_disagreement_count S i j hi hj hij k hk,
    weight_sphere_oriented_disagreement_count S j i hj hi hij.symm k hk]
  omega

/-- Exact binomial identity for the disagreement probability; this avoids
asymptotic approximation in the fixed-weight spectral-gap argument. -/
theorem binomial_disagreement_identity (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.choose k * k * (n - k) = n * (n - 1) * (n - 2).choose (k - 1) := by
  have h₁ := Nat.choose_mul (n := n) (k := k) (s := 1) hk
  simp only [Nat.choose_one_right] at h₁
  have h₂ := Nat.choose_mul_succ_eq (n - 2) (k - 1)
  have hn' : n - 2 + 1 = n - 1 := by omega
  have hnk : n - 1 - (k - 1) = n - k := by omega
  rw [hn', hnk] at h₂
  calc
    _ = n * (n - 1).choose (k - 1) * (n - k) := by rw [h₁]
    _ = n * ((n - 1).choose (k - 1) * (n - k)) := by ring
    _ = n * ((n - 2).choose (k - 1) * (n - 1)) := by rw [h₂]
    _ = _ := by ring
/-- The exact probability of two unequal prescribed bits under uniform
fixed-weight sampling. -/
theorem binomial_disagreement_ratio (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    (2 : ℝ) * (n - 2).choose (k - 1) / n.choose k =
      2 * (k : ℝ) * (n - k : ℕ) / ((n : ℝ) * (n - 1 : ℕ)) := by
  have hc : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have hn₀ : (n : ℝ) ≠ 0 := by positivity
  have hn₁' : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  apply (div_eq_div_iff hc (mul_ne_zero hn₀ hn₁')).mpr
  have hi : (n.choose k : ℝ) * k * (n - k : ℕ) =
      (n : ℝ) * (n - 1 : ℕ) * (n - 2).choose (k - 1) := by
    exact_mod_cast binomial_disagreement_identity n k hn hk hkn
  nlinarith only [hi]

/-- In the central quarter-to-three-quarter range the two-coordinate
swap removes at least three eighths of the uniform sphere mass. -/
theorem central_weight_disagreement_lower (n k : ℕ) (hn : 2 ≤ n)
    (hlo : (n : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * n / 4) :
    (3 / 8 : ℝ) ≤ (2 : ℝ) * (n - 2).choose (k - 1) / n.choose k := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : 1 ≤ k := by
    by_contra h
    have hz : k = 0 := by omega
    simp only [hz, Nat.cast_zero] at hlo
    linarith only [hlo, hnR]
  have hkn : k ≤ n := by exact_mod_cast (show (k : ℝ) ≤ n by linarith only [hhi, hnR])
  rw [binomial_disagreement_ratio n k hn hk hkn]
  have hn₀ : (0 : ℝ) < n := by positivity
  have hn₁ : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (by omega : 0 < n - 1)
  apply (le_div_iff₀ (mul_pos hn₀ hn₁)).mpr
  have hprod : 0 ≤ ((k : ℝ) - n / 4) * (3 * n / 4 - k) :=
    mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
  have hsub : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hkn
  have hpred : ((n - 1 : ℕ) : ℝ) = n - 1 := by simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n))
  rw [hsub, hpred]
  nlinarith only [hprod, hnR]
end BinaryAdjacencyRank
