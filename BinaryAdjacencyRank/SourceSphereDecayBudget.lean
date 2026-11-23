module
public import BinaryAdjacencyRank.UniformSourceLogBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- One absolute distance multiple absorbs the sphere prefactor, every
registered binary character, and any prescribed polynomial error budget. -/
theorem exists_source_sphere_distance_budget (C κ B : ℝ)
    (hC : 0 < C) (hκ : 0 < κ) (hB : 0 ≤ B) :
    ∃ K : ℝ, 0 < K ∧ ∀ (r m D : ℝ) (s : ℕ),
      0 < r → 1 ≤ Real.log r → 0 ≤ m → m ≤ r →
      K*((s : ℝ)+Real.log r) ≤ D →
      (2:ℝ)^s*C*Real.sqrt m*Real.exp (-κ*(D-1)) ≤ Real.exp (-B*Real.log r) := by
  let A := max 1 C
  let P := Real.log 2+B+Real.log A+κ+2
  let K := P/κ
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hCA : C ≤ A := le_max_right _ _
  have hlog₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA₁
  have hP : 0 < P := by dsimp [P]; positivity
  have hK : 0 < K := div_pos hP hκ
  have hκK : κ*K = P := by dsimp [K]; field_simp
  have hP₂ : Real.log 2 ≤ P := by dsimp [P]; linarith only [hB,hlogA,hκ]
  have hP₃ : B+1/2+Real.log A+κ ≤ P := by dsimp [P]; linarith only [hlog₂]
  refine ⟨K,hK,?_⟩
  intro r m D s hr hL hm hmr hD
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have h₁ := mul_le_mul_of_nonneg_left hD hκ.le
  rw [← mul_assoc,hκK] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hP₂ (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  have h₃ := mul_le_mul_of_nonneg_right hP₃ hL₀
  have h₄ := mul_le_mul_of_nonneg_left hL (add_nonneg hlogA hκ.le)
  have hexp : (s : ℝ)*Real.log 2+Real.log A+(1/2 : ℝ)*Real.log r-κ*(D-1) ≤ -B*Real.log r := by
    nlinarith only [h₁,h₂,h₃,h₄]
  have hroot : Real.sqrt m ≤ Real.exp ((1/2 : ℝ)*Real.log r) := by
    rw [show (1/2 : ℝ)*Real.log r = Real.log r/2 by ring,Real.exp_half,Real.exp_log hr]
    exact Real.sqrt_le_sqrt hmr
  calc
    _ ≤ (2:ℝ)^s*A*Real.exp ((1/2 : ℝ)*Real.log r)*Real.exp (-κ*(D-1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hCA (by positivity)) hroot (Real.sqrt_nonneg _) (by positivity)) (Real.exp_pos _).le
    _ = Real.exp ((s : ℝ)*Real.log 2+Real.log A+(1/2 : ℝ)*Real.log r-κ*(D-1)) := by
      rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log hA]
      rw [show -κ*(D-1) = -(κ*(D-1)) by ring,Real.exp_neg]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr hexp
end BinaryAdjacencyRank
