module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A literal integer cutoff controls the exceptional-dimension tail
using the terminal class logarithmic mass H. -/
theorem source_exceptional_cutoff_bounds (H b z : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) :
    4*H/(b*z)+1 ≤ ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ∧
      ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ≤ 4*H/(b*z)+2 := by
  have h₁ := Nat.le_ceil (4*H/(b*z))
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ 4*H/(b*z) by positivity)
  push_cast
  constructor <;> linarith only [h₁,h₂]

/-- The source cutoff yields the exact exponential tail inequality,
with half the genericity exponent reserved for row-character multiplicity. -/
theorem source_exceptional_cutoff_decay (H b c z t : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) (hcb : c ≤ b)
    (ht : t ≤ b*z/2) :
    2*H-(b*z-t)*((⌈4*H/(b*z)⌉₊+1 : ℕ)+1 : ℕ) ≤ -c*z := by
  have hq := (source_exceptional_cutoff_bounds H b z hH hb hz).1
  have hq₀ : 0 ≤ ((⌈4*H/(b*z)⌉₊+1 : ℕ)+1 : ℕ) := Nat.zero_le _
  have hm := mul_le_mul_of_nonneg_left hq (mul_pos hb hz).le
  have hid : (b*z)*(4*H/(b*z)+1) = 4*H+b*z := by field_simp
  rw [hid] at hm
  have hqn : (((⌈4*H/(b*z)⌉₊+1 : ℕ)+1 : ℕ) : ℝ) = ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ)+1 := by push_cast; ring
  have hmul := mul_le_mul_of_nonneg_right ht (show 0 ≤ (((⌈4*H/(b*z)⌉₊+1 : ℕ)+1 : ℕ) : ℝ) by positivity)
  have hcz := mul_le_mul_of_nonneg_right hcb hz.le
  rw [hqn] at hmul ⊢
  nlinarith only [hm,hmul,hcz]

/-- The same cutoff has the required character-multiplicity cost when
the two source group ratios meet an explicit finite budget. -/
theorem source_exceptional_cutoff_cost (H b c z s ell C δ : ℝ)
    (hH : 0 ≤ H) (hb : 0 < b) (hz : 0 < z) (hs : 0 ≤ s) (hell : 0 ≤ ell)
    (hC : 0 ≤ C) (hHs : H ≤ C*s*z)
    (hratio : ell*s/z ≤ δ) (hsmall : ell/z ≤ δ)
    (hδ : δ*((4*C/b)+2) ≤ c/4) :
    ell*((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ≤ c*z/4 := by
  have hq := (source_exceptional_cutoff_bounds H b z hH hb hz).2
  have hHratio : 4*H/(b*z) ≤ (4*C/b)*s := by
    apply (div_le_iff₀ (mul_pos hb hz)).mpr
    have hm := mul_le_mul_of_nonneg_left hHs (by norm_num : (0:ℝ) ≤ 4)
    convert hm using 1 <;> field_simp <;> ring
  have hq' : ((⌈4*H/(b*z)⌉₊+1 : ℕ) : ℝ) ≤ (4*C/b)*s+2 := by linarith only [hq,hHratio]
  have hm := mul_le_mul_of_nonneg_left hq' hell
  have h₁ := (div_le_iff₀ hz).mp hratio
  have h₂ := (div_le_iff₀ hz).mp hsmall
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*C/b by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hδ hz.le
  nlinarith only [hm,h₂,h₃,h₄]
end BinaryAdjacencyRank
