module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A bounded real coefficient has a two-point integer rounding law with
exact mean, the same integer capacity and error at most one at every outcome. -/
theorem exists_two_point_integer_rounding (a : ℝ) (K : ℕ) (ha : |a| ≤ (K : ℝ)) :
    ∃ (μ : Bool → ℝ) (r : Bool → ℤ),
      (∀ b, 0 ≤ μ b) ∧ (∑ b, μ b) = 1 ∧ (∑ b, μ b * (r b : ℝ)) = a ∧
      (∀ b, |(r b : ℝ)| ≤ (K : ℝ)) ∧ (∀ b, |(r b : ℝ) - a| ≤ 1) := by
  let l := ⌊a⌋
  let u := ⌈a⌉
  let p := a - (l : ℝ)
  let μ : Bool → ℝ := fun b => if b then p else 1 - p
  let r : Bool → ℤ := fun b => if b then u else l
  have hl : (l : ℝ) ≤ a := Int.floor_le a
  have hu : a ≤ (u : ℝ) := Int.le_ceil a
  have hnext : a < (l : ℝ) + 1 := Int.lt_floor_add_one a
  have hp₀ : 0 ≤ p := by dsimp [p]; linarith only [hl]
  have hp₁ : p ≤ 1 := by dsimp [p]; linarith only [hnext]
  have hlu : l ≤ u := Int.floor_le_ceil a
  have hul : u ≤ l + 1 := Int.ceil_le_floor_add_one a
  have hstep : (u : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hul
  have hcapl : -(K : ℤ) ≤ l := Int.le_floor.mpr (by
    have hh := (abs_le.mp ha).1
    simpa only [Int.cast_neg, Int.cast_natCast] using hh)
  have hcapu : u ≤ (K : ℤ) := Int.ceil_le.mpr (by
    simpa only [Int.cast_natCast] using (abs_le.mp ha).2)
  have hsumBool (f : Bool → ℝ) : (∑ b : Bool, f b) = f false + f true := by simp [add_comm]
  refine ⟨μ, r, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> dsimp [μ] <;> linarith only [hp₀, hp₁]
  · rw [hsumBool]
    dsimp [μ]
    ring
  · rw [hsumBool]
    dsimp [μ, r]
    by_cases heq : u = l
    · have heqR : (u : ℝ) = (l : ℝ) := by exact_mod_cast heq
      have haeq : a = (l : ℝ) := by linarith only [hl, hu, heqR]
      rw [heqR, haeq]
      dsimp [p]
      ring
    · have huadd : u = l + 1 := by omega
      have huaddR : (u : ℝ) = (l : ℝ) + 1 := by exact_mod_cast huadd
      rw [huaddR]
      dsimp [p]
      ring
  · intro b
    apply abs_le.mpr
    have hcaplR : -(K : ℝ) ≤ (l : ℝ) := by exact_mod_cast hcapl
    have hcapuR : (u : ℝ) ≤ (K : ℝ) := by exact_mod_cast hcapu
    have hluR : (l : ℝ) ≤ (u : ℝ) := by exact_mod_cast hlu
    cases b <;> dsimp [r] <;> constructor <;> linarith only [hcaplR, hcapuR, hluR]
  · intro b
    apply abs_le.mpr
    cases b <;> dsimp [r] <;> constructor <;> linarith only [hl, hu, hnext, hstep]

end BinaryAdjacencyRank
