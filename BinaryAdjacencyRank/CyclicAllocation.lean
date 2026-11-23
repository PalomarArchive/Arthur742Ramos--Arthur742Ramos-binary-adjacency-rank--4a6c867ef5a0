module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact load at a position after a cyclic list has allocated n incidences. -/
theorem cyclic_prefix_load (t n : ℕ) (ht : 0 < t) (i : Fin t) :
    (∑ k : Fin n, if (k : ℕ) % t = (i : ℕ) then (1 : ℕ) else 0) =
      n / t + if (i : ℕ) < n % t then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_div]
    have hr := Nat.mod_lt n ht
    have him := i.isLt
    have hmod : (n + 1) % t = (n % t + 1) % t := (Nat.mod_add_mod n t 1).symm
    by_cases hwrap : n % t + 1 = t
    · have hm : (n + 1) % t = 0 := by rw [hmod, hwrap, Nat.mod_self]
      have hd : t ∣ n + 1 := Nat.dvd_of_mod_eq_zero hm
      rw [hm, if_pos hd]
      split_ifs <;> omega
    · have hlt : n % t + 1 < t := by omega
      have hm : (n + 1) % t = n % t + 1 := by rw [hmod, Nat.mod_eq_of_lt hlt]
      have hd : ¬t ∣ n + 1 := by
        intro h
        have hz := Nat.mod_eq_zero_of_dvd h
        omega
      rw [hm, if_neg hd]
      split_ifs <;> omega

/-- A cyclic allocation has at most one unit of load discrepancy. -/
theorem cyclic_prefix_load_discrepancy (t n : ℕ) (ht : 0 < t) (i : Fin t) :
    abs ((∑ k : Fin n, if (k : ℕ) % t = (i : ℕ) then (1 : ℕ) else 0 : ℕ) -
      (n : ℝ) / t) ≤ 1 := by
  rw [cyclic_prefix_load t n ht i]
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hrem : (0 : ℝ) ≤ (n % t : ℕ) := by positivity
  have hremt : ((n % t : ℕ) : ℝ) < t := by exact_mod_cast Nat.mod_lt n ht
  have hdecomp : (n : ℝ) = (n / t : ℕ) * (t : ℝ) + (n % t : ℕ) := by
    exact_mod_cast (Nat.div_add_mod' n t).symm
  have hratio : (n : ℝ) / t = (n / t : ℕ) + ((n % t : ℕ) : ℝ) / t := by
    apply (div_eq_iff htR.ne').mpr
    rw [add_mul, div_mul_cancel₀ _ htR.ne']
    exact hdecomp
  have hfrac₀ : (0 : ℝ) ≤ (n % t : ℕ) / (t : ℝ) := div_nonneg hrem htR.le
  have hfrac₁ : ((n % t : ℕ) : ℝ) / t < 1 := (div_lt_one htR).mpr hremt
  apply (abs_le).mpr
  split_ifs <;> push_cast <;> rw [hratio] <;> constructor <;> linarith only [hfrac₀, hfrac₁]

/-- A vertex with at most t consecutive cyclic incidences has distinct neighbors. -/
theorem cyclic_interval_injective (t ℓ offset : ℕ) (ht : 0 < t) (hℓ : ℓ ≤ t) :
    Function.Injective (fun i : Fin ℓ => (offset + (i : ℕ)) % t) := by
  intro i j hij
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hm : ((offset + (i : ℕ)) : ℤ) % (t : ℤ) = (offset + (j : ℕ) : ℤ) % (t : ℤ) := by
    exact_mod_cast hij
  have hdiv : (t : ℤ) ∣ (i : ℤ) - (j : ℤ) := by
    have hcon := Int.modEq_iff_dvd.mp hm
    convert (dvd_neg.mpr hcon) using 1 <;> push_cast <;> ring
  have hlow : -(t : ℤ) < (i : ℤ) - (j : ℤ) := by omega
  have hhigh : (i : ℤ) - (j : ℤ) < t := by omega
  have hz : (i : ℤ) - (j : ℤ) = 0 := by
    obtain ⟨a, ha⟩ := hdiv
    have htZ : (0 : ℤ) < t := by omega
    by_cases hapos : 0 < a
    · have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ a by omega) htZ.le
      nlinarith only [ha, hhigh, this]
    · by_cases haneg : a < 0
      · have := mul_le_mul_of_nonneg_left (show a ≤ (-1 : ℤ) by omega) htZ.le
        nlinarith only [ha, hlow, this]
      · have : a = 0 := by omega
        simp_all
  omega

/-- Rotating the cyclic list preserves the one-unit load discrepancy. -/
theorem cyclic_interval_load_discrepancy (t n offset : ℕ) (ht : 0 < t) (i : Fin t) :
    abs ((∑ k : Fin n, if (offset + (k : ℕ)) % t = (i : ℕ) then (1 : ℕ) else 0 : ℕ) -
      (n : ℝ) / t) ≤ 1 := by
  let r := offset % t
  let j := if (i : ℕ) < r then (i : ℕ) + t - r else (i : ℕ) - r
  have hr : r < t := Nat.mod_lt offset ht
  have hi := i.isLt
  have hj : j < t := by dsimp [j]; split_ifs <;> omega
  have hrot : (offset + j) % t = (i : ℕ) := by
    rw [← Nat.mod_add_mod offset t j]
    change (r + j) % t = (i : ℕ)
    dsimp [j]
    split_ifs with h
    · have hh : r + ((i : ℕ) + t - r) = (i : ℕ) + t := by omega
      rw [hh, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have hh : r + ((i : ℕ) - r) = (i : ℕ) := by omega
      rw [hh, Nat.mod_eq_of_lt hi]
  have heq (k : ℕ) : (offset + k) % t = (i : ℕ) ↔ k % t = j := by
    constructor
    · intro h
      have hh : offset + k ≡ offset + j [MOD t] := by
        change (offset + k) % t = (offset + j) % t
        rw [hrot]
        exact h
      have hc := Nat.ModEq.add_left_cancel' offset hh
      change k % t = j % t at hc
      simpa only [Nat.mod_eq_of_lt hj] using hc
    · intro h
      have hh : k ≡ j [MOD t] := by
        change k % t = j % t
        rw [Nat.mod_eq_of_lt hj]
        exact h
      have hc := Nat.ModEq.add_left offset hh
      change (offset + k) % t = (offset + j) % t at hc
      simpa only [hrot] using hc
  have hsum : (∑ k : Fin n, if (offset + (k : ℕ)) % t = (i : ℕ) then (1 : ℕ) else 0) =
      ∑ k : Fin n, if (k : ℕ) % t = j then (1 : ℕ) else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    simp only [heq]
  rw [hsum]
  exact cyclic_prefix_load_discrepancy t n ht ⟨j, hj⟩
end BinaryAdjacencyRank
