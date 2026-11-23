module
public import BinaryAdjacencyRank.SourceRoleRounding
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source distance threshold and one-third integer radius satisfy
both sphere-gap separations and the frozen-coordinate deletion budget. -/
theorem source_slicing_distance_rounding (K s L : ℝ) (m : ℕ)
    (hK : 0 ≤ K) (hs : 0 ≤ s) (hL : 1 ≤ L) (hm : 2 ≤ m)
    (hsquare : 4*(K+2)*(s+L)^2 ≤ (m : ℝ)/24) :
    let D := ⌈3*(K+2)*(s+L)⌉₊
    let R := D/3
    0 < D ∧ K*(s+L) ≤ (R : ℝ) ∧
      (D : ℝ) ≤ 4*(K+2)*(s+L) ∧ (D : ℝ) ≤ (m : ℝ)/24 ∧
      s*(D : ℝ) ≤ (m : ℝ)/24 ∧ 2*R < D+1 ∧
      ∀ J : ℕ, (J : ℝ) ≤ s*(D : ℝ) → J ≤ m ∧ 2*R < m-J := by
  dsimp only
  let D := ⌈3*(K+2)*(s+L)⌉₊
  have hsum : 1 ≤ s+L := by linarith only [hs,hL]
  have hsum₀ : 0 ≤ s+L := zero_le_one.trans hsum
  have hK₂ : 2 ≤ K+2 := by linarith only [hK]
  have hKpos : 0 < K+2 := by linarith only [hK]
  have hbase : 6 ≤ 3*(K+2)*(s+L) := by
    have hh := mul_le_mul hK₂ hsum (by norm_num : (0:ℝ) ≤ 1) hKpos.le
    nlinarith only [hh]
  have hlow : 3*(K+2)*(s+L) ≤ (D : ℝ) := Nat.le_ceil _
  have hu : (D : ℝ) < 3*(K+2)*(s+L)+1 := Nat.ceil_lt_add_one (by positivity)
  have hDpos : 0 < D := by
    have hh : (0:ℝ) < D := by linarith only [hlow,hbase]
    exact_mod_cast hh
  have hDupper : (D : ℝ) ≤ 4*(K+2)*(s+L) := by
    have hh := mul_le_mul hK₂ hsum (by norm_num : (0:ℝ) ≤ 1) hKpos.le
    nlinarith only [hu,hh]
  have hRfloor : (D : ℝ) ≤ 3*(D/3 : ℕ)+2 := by
    have hh : D ≤ 3*(D/3)+2 := by omega
    exact_mod_cast hh
  have hRlow : K*(s+L) ≤ (D/3 : ℕ) := by nlinarith only [hlow,hRfloor,hsum]
  have hsumSquare : s+L ≤ (s+L)^2 := by nlinarith only [hsum]
  have hDsmall : (D : ℝ) ≤ (m : ℝ)/24 := by
    have hh := mul_le_mul_of_nonneg_left hsumSquare (show 0 ≤ 4*(K+2) by positivity)
    exact hDupper.trans (hh.trans hsquare)
  have hJsmall : s*(D : ℝ) ≤ (m : ℝ)/24 := by
    have hh := mul_le_mul_of_nonneg_left hDupper hs
    have hsSum : s ≤ s+L := by linarith only [hL]
    have hh' := mul_le_mul_of_nonneg_left hsSum (show 0 ≤ 4*(K+2)*(s+L) by positivity)
    nlinarith only [hh,hh',hsquare]
  refine ⟨hDpos,hRlow,hDupper,hDsmall,hJsmall,by omega,?_⟩
  intro J hJ
  have hJ' : (J : ℝ) ≤ (m : ℝ)/24 := hJ.trans hJsmall
  have hJm : J ≤ m := by
    have hh : (J : ℝ) ≤ m := by nlinarith only [hJ',(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    exact_mod_cast hh
  refine ⟨hJm,?_⟩
  have hR : (2*(D/3) : ℕ) ≤ D := by omega
  have hR' : ((2*(D/3) : ℕ) : ℝ) ≤ D := by exact_mod_cast hR
  have hsub : ((m-J : ℕ) : ℝ) = (m : ℝ)-J := Nat.cast_sub hJm
  have hmpos : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hh : ((2*(D/3) : ℕ) : ℝ) < ((m-J : ℕ) : ℝ) := by
    rw [hsub]
    linarith only [hR',hDsmall,hJ',hmpos]
  exact_mod_cast hh
end BinaryAdjacencyRank
