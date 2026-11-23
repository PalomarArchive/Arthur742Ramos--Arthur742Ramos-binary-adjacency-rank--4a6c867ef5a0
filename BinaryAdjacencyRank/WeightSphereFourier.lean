module
public import BinaryAdjacencyRank.PairedSphereCancellation
public import BinaryAdjacencyRank.InjectiveIIDMarginal
public import BinaryAdjacencyRank.BinaryWeightSphere
public import BinaryAdjacencyRank.BinomialSphereMass
public import BinaryAdjacencyRank.CrossMaskPairs
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Disjoint cross-mask pair cancellation gives the collision-probability
power for the exact signed sphere numerator. -/
theorem weight_sphere_collision_numerator {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
    (pairs : J × Bool ↪ I) (v : I → ZMod 2)
    (hv : ∀ j, v (pairs (j,false)) = 1 ∧ v (pairs (j,true)) = 0)
    (μ : ZMod 2 → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a = 1) (k : ℕ) :
    |∑ x : I → ZMod 2, (∏ l, μ (x l)) *
      (if (Finset.univ.filter (fun l => x l = 1)).card = k then binarySign (∑ l, v l * x l) else 0)| ≤
        (∑ a : ZMod 2, μ a ^ 2) ^ Fintype.card J := by
  have hh := paired_weight_sphere_numerator_bound pairs v hv μ hμ hmass k
  simp only [Finset.sum_boole, Nat.cast_id] at hh
  exact hh.trans_eq (finite_iid_disjoint_pair_agreement pairs μ hmass)

/-- The signed tilted sphere numerator factors as the sphere's Bernoulli
weight times the unweighted character sum. -/
theorem tilted_sphere_character_numerator {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (v : I → ZMod 2) (k : ℕ) :
    (∑ x : I → ZMod 2, (∏ l, if x l = 1 then p else 1 - p) *
      (if (Finset.univ.filter (fun l => x l = 1)).card = k then binarySign (∑ l, v l * x l) else 0)) =
      (p ^ k * (1 - p) ^ (Fintype.card I - k)) *
        (∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
          (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) := by
  classical
  have he (x : I → ZMod 2) :
      (∏ l, if x l = 1 then p else 1 - p) *
        (if (Finset.univ.filter (fun l => x l = 1)).card = k then binarySign (∑ l, v l * x l) else 0) =
      if (Finset.univ.filter (fun l => x l = 1)).card = k then
        (p ^ k * (1 - p) ^ (Fintype.card I - k)) * binarySign (∑ l, v l * x l) else 0 := by
    split_ifs with hx
    · rw [binary_word_bernoulli_weight, hx]
    · exact mul_zero _
  simp_rw [he]
  rw [← Finset.sum_filter, Finset.mul_sum]
/-- The square-root-prefactor sphere Fourier estimate from disjoint
cross-mask pairs, with explicit constants throughout the central range. -/
theorem central_sphere_fourier_bound_of_pairs {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [LinearOrder J]
    (pairs : J × Bool ↪ I) (v : I → ZMod 2)
    (hv : ∀ j, v (pairs (j,false)) = 1 ∧ v (pairs (j,true)) = 0)
    (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    |(∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
        (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
        ((Fintype.card I).choose k : ℝ)| ≤
      (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        (5 / 8 : ℝ) ^ Fintype.card J := by
  classical
  let n := Fintype.card I
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith only [hnR]
  have hk : 0 < k := by
    by_contra h
    have hz : k = 0 := by omega
    simp only [hz, Nat.cast_zero] at hlo
    linarith only [hlo, hnR]
  have hkn : k < n := by
    exact_mod_cast (show (k : ℝ) < n by linarith only [hhi, hnR])
  let p : ℝ := k / (n : ℝ)
  have hp₀ : 1 / 4 ≤ p := (le_div_iff₀ hnpos).mpr (by dsimp [n] at *; linarith only [hlo])
  have hp₁ : p ≤ 3 / 4 := (div_le_iff₀ hnpos).mpr (by dsimp [n] at *; linarith only [hhi])
  let μ : ZMod 2 → ℝ := fun a => if a = 1 then p else 1 - p
  have hμ (a : ZMod 2) : 0 ≤ μ a := by dsimp [μ]; split_ifs <;> linarith only [hp₀, hp₁]
  have hmass : ∑ a, μ a = 1 := by rw [binary_scalar_two_point_sum]; ring
  have hcollision : (∑ a : ZMod 2, μ a ^ 2) ≤ 5 / 8 := by
    have he (a : ZMod 2) : μ a ^ 2 = if a = 1 then p ^ 2 else (1 - p) ^ 2 := by
      dsimp [μ]
      split_ifs <;> rfl
    simp_rw [he]
    rw [binary_scalar_two_point_sum]
    have hh := mul_nonneg (sub_nonneg.mpr hp₀) (sub_nonneg.mpr hp₁)
    nlinarith only [hh]
  have hnum := weight_sphere_collision_numerator pairs v hv μ hμ hmass k
  have hpow := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hcollision (Fintype.card J)
  have hnum' := hnum.trans hpow
  rw [tilted_sphere_character_numerator] at hnum'
  let S : ℝ := ∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)
  let C : ℝ := p ^ k * (1 - p) ^ (n - k)
  let D : ℝ := (n.choose k : ℝ) * C
  let A : ℝ := Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt n)
  let F : ℝ := |S / (n.choose k : ℝ)|
  have hppos : 0 < p := by linarith only [hp₀]
  have hqpos : 0 < 1 - p := by linarith only [hp₁]
  have hc : (0 : ℝ) < C := by dsimp [C]; exact mul_pos (pow_pos hppos _) (pow_pos hqpos _)
  have hcard : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have hF : 0 ≤ F := abs_nonneg _
  have hDF : D * F = C * |S| := by
    dsimp [D, F]
    rw [abs_div, abs_of_pos hcard]
    field_simp
  have hDFbound : D * F ≤ (5 / 8 : ℝ) ^ Fintype.card J := by
    rw [hDF]
    change |C * S| ≤ _ at hnum'
    rw [abs_mul, abs_of_pos hc] at hnum'
    exact hnum' 
  have hD : A ≤ D := by
    have hh := tilted_binomial_sphere_mass_lower n k hk hkn
    simpa only [A, D, C, p, mul_assoc] using hh
  have hAF : A * F ≤ (5 / 8 : ℝ) ^ Fintype.card J :=
    (mul_le_mul_of_nonneg_right hD hF).trans hDFbound
  have hA : 0 < A := by dsimp [A]; positivity
  have hh : F ≤ (5 / 8 : ℝ) ^ Fintype.card J / A :=
    (le_div_iff₀ hA).mpr (by simpa only [mul_comm] using hAF)
  have heq : (5 / 8 : ℝ) ^ Fintype.card J / A =
      (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt n * (5 / 8 : ℝ) ^ Fintype.card J := by
    dsimp [A]
    field_simp
  exact hh.trans_eq heq
/-- The manuscript's Krawtchouk Fourier decay estimate on the central
fixed-weight binary sphere, with explicit absolute constants. -/
theorem central_weight_sphere_fourier_decay {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ZMod 2) (k : ℕ) (hn : 2 ≤ Fintype.card I)
    (hlo : (Fintype.card I : ℝ) / 4 ≤ k) (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4) :
    let b := (Finset.univ.filter (fun l => v l = 1)).card
    |(∑ x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
        (Finset.univ.filter (fun l => x l = 1)).card = k), binarySign (∑ l, v l * x l)) /
        ((Fintype.card I).choose k : ℝ)| ≤
      (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * (min b (Fintype.card I - b) : ℕ)) := by
  classical
  obtain ⟨pairs, hpairs⟩ := exists_disjoint_cross_mask_pairs v
  have hh := central_sphere_fourier_bound_of_pairs pairs v hpairs k hn hlo hhi
  simp only [Fintype.card_fin] at hh
  have he : Real.exp (-Real.log (8 / 5 : ℝ)) = (5 / 8 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 8 / 5)]
    norm_num
  have hpow (q : ℕ) : (5 / 8 : ℝ) ^ q = Real.exp (-Real.log (8 / 5 : ℝ) * q) := by
    rw [mul_comm (-Real.log (8 / 5 : ℝ)), Real.exp_nat_mul, he]
  simpa only [hpow] using hh
end BinaryAdjacencyRank
