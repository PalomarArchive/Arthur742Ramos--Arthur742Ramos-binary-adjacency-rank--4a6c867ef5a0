module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Analysis.SpecialFunctions.Stirling
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A global upper Stirling bound obtained from monotonicity of the
normalized factorial sequence, including every positive integer. -/
theorem factorial_sqrt_upper (n : ℕ) (hn : 0 < n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  have hh := Stirling.stirlingSeq'_antitone (Nat.zero_le (n - 1))
  have hh' : Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
    simpa only [Function.comp_apply, Nat.succ_eq_add_one, Nat.zero_add, Nat.sub_add_cancel hn, Stirling.stirlingSeq_one] using hh
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : 0 < Real.sqrt (2 * n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hb := (div_le_iff₀ hd).mp hh'
  calc
    _ ≤ (Real.exp 1 / Real.sqrt 2) * (Real.sqrt (2 * n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n) := hb
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp

/-- A global lower Stirling bound in the same square-root normalization. -/
theorem factorial_sqrt_lower (n : ℕ) :
    Real.sqrt (2 * Real.pi) * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hh := Stirling.le_factorial_stirling n
  simpa only [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)] using hh

/-- Exact cancellation of the tilted binomial powers when k+q=n. -/
theorem binomial_tilt_power_identity (n k q : ℕ) (hn : n ≠ 0) (hkq : k + q = n) :
    ((k : ℝ) / Real.exp 1) ^ k * ((q : ℝ) / Real.exp 1) ^ q =
      ((n : ℝ) / Real.exp 1) ^ n * ((k : ℝ) / n) ^ k * ((q : ℝ) / n) ^ q := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hp : ((n : ℝ) / Real.exp 1) ^ n =
      ((n : ℝ) / Real.exp 1) ^ k * ((n : ℝ) / Real.exp 1) ^ q := by
    rw [← pow_add, hkq]
  rw [hp]
  simp only [div_pow]
  field_simp
/-- The Bernoulli law tilted to k/n assigns at least an absolute constant
over sqrt(n) to the weight-k sphere. This is the conditioning denominator
in the manuscript's Krawtchouk estimate. -/
theorem tilted_binomial_sphere_mass_lower (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    Real.sqrt (2 * Real.pi) / (Real.exp 1 ^ 2 * Real.sqrt n) ≤
      (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k) := by
  let q := n - k
  have hq : 0 < q := by dsimp [q]; omega
  have hkq : k + q = n := by dsimp [q]; omega
  have hn : 0 < n := hk.trans hkn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqcast : (q : ℝ) = n - k := Nat.cast_sub hkn.le
  have hpq : 1 - (k : ℝ) / n = (q : ℝ) / n := by rw [hqcast]; field_simp
  rw [hpq]
  let P : ℝ := ((k : ℝ) / n) ^ k * ((q : ℝ) / n) ^ q
  let Q : ℝ := ((k : ℝ) / Real.exp 1) ^ k * ((q : ℝ) / Real.exp 1) ^ q
  let A : ℝ := Real.sqrt (2 * Real.pi)
  let B : ℝ := Real.exp 1 ^ 2
  let W : ℝ := (n.choose k : ℝ) * P
  have hP : 0 < P := by dsimp [P]; positivity
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hfac : (n.choose k : ℝ) * k.factorial * q.factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have htilt : ((n : ℝ) / Real.exp 1) ^ n * P = Q := by
    simpa only [P, Q, mul_assoc] using (binomial_tilt_power_identity n k q hn.ne' hkq).symm
  have hlo : A * Real.sqrt n * Q ≤
      ((k.factorial : ℝ) * q.factorial) * W := by
    have hh := mul_le_mul_of_nonneg_right (factorial_sqrt_lower n) hP.le
    calc
      _ = (A * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) * P := by rw [← htilt]; ring
      _ ≤ (n.factorial : ℝ) * P := hh
      _ = _ := by dsimp [W]; rw [← hfac]; ring
  have hhi : ((k.factorial : ℝ) * q.factorial) * W ≤
      (B * Real.sqrt k * Real.sqrt q) * Q * W := by
    have hh := mul_le_mul (factorial_sqrt_upper k hk) (factorial_sqrt_upper q hq)
      (by positivity : (0 : ℝ) ≤ q.factorial) (by positivity)
    have hh' := mul_le_mul_of_nonneg_right hh hW
    convert hh' using 1 <;> dsimp [B, Q] <;> ring
  have hcancel : A * Real.sqrt n ≤ (B * Real.sqrt k * Real.sqrt q) * W := by
    apply (mul_le_mul_iff_left₀ hQ).mp
    have hh := hlo.trans hhi
    convert hh using 1 <;> ring
  have hroot : Real.sqrt k * Real.sqrt q ≤ (n : ℝ) := by
    have hkroot := Real.sqrt_le_sqrt (show (k : ℝ) ≤ n by exact_mod_cast hkn.le)
    have hqroot := Real.sqrt_le_sqrt (show (q : ℝ) ≤ n by exact_mod_cast (show q ≤ n by dsimp [q]; omega))
    have hh := mul_le_mul hkroot hqroot (Real.sqrt_nonneg q) (Real.sqrt_nonneg n)
    simpa only [Real.mul_self_sqrt hnR.le] using hh
  have hfinal : A * Real.sqrt n ≤ B * n * W :=
    hcancel.trans (mul_le_mul_of_nonneg_right
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hroot hB) hW)
  have hrootpos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnR
  have hlast : A ≤ W * (B * Real.sqrt n) := by
    apply (mul_le_mul_iff_left₀ hrootpos).mp
    calc
      _ ≤ B * n * W := hfinal
      _ = W * B * (Real.sqrt n * Real.sqrt n) := by rw [Real.mul_self_sqrt hnR.le]; ring
      _ = _ := by ring
  have hden : 0 < B * Real.sqrt n := by dsimp [B]; positivity
  have hh := (div_le_iff₀ hden).mpr hlast
  simpa only [A, B, W, P, q, mul_assoc] using hh
end BinaryAdjacencyRank
