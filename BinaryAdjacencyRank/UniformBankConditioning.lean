module
public import BinaryAdjacencyRank.SphereCosetNonempty
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Restricting the uniform bank to a subset counts its actual vertices. -/
theorem uniform_bank_restricted_sum {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A B : Finset Ω) (hAB : A ⊆ B) (f : Ω → ℝ) :
    (∑ x : Ω, if x ∈ A then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) =
      (∑ x ∈ A, f x) / B.card := by
  classical
  have he (x : Ω) : (if x ∈ A then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) =
      if x ∈ A then f x / B.card else 0 := by
    by_cases hx : x ∈ A
    · rw [if_pos hx,if_pos (hAB hx),if_pos hx]
      ring
    · rw [if_neg hx,if_neg hx]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact (Finset.sum_div ..).symm

/-- A conditional uniform-bank average is the exact uniform average of
the retained physical subset, including the empty subset convention. -/
theorem conditioned_uniform_bank_average {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (A B : Finset Ω) (hAB : A ⊆ B) (f : Ω → ℝ) :
    (∑ x : Ω, if x ∈ A then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) /
      (∑ x : Ω, if x ∈ A then (if x ∈ B then 1 / (B.card : ℝ) else 0) else 0) =
        (∑ x ∈ A, f x) / A.card := by
  classical
  have hd : (∑ x : Ω, if x ∈ A then (if x ∈ B then 1 / (B.card : ℝ) else 0) else 0) =
      (A.card : ℝ) / B.card := by
    have hh := uniform_bank_restricted_sum A B hAB (fun _ => 1)
    simpa only [mul_one,Finset.sum_const,nsmul_eq_mul,mul_one] using hh
  rw [uniform_bank_restricted_sum A B hAB f,hd]
  by_cases hA : A.card = 0
  · have hA' : A = ∅ := Finset.card_eq_zero.mp hA
    simp [hA']
  · have hB : B.card ≠ 0 := by
      have hh := Finset.card_le_card hAB
      omega
    have hAR : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
    have hBR : (B.card : ℝ) ≠ 0 := by exact_mod_cast hB
    field_simp

/-- Conditioning a physical uniform bank on any event is exactly uniform
on its filtered vertices. -/
theorem uniform_bank_conditioned_event_average {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (P : Ω → Prop) [DecidablePred P] (f : Ω → ℝ) :
    (∑ x : Ω, if P x then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) /
      (∑ x : Ω, if P x then (if x ∈ B then 1 / (B.card : ℝ) else 0) else 0) =
        (∑ x ∈ B.filter P, f x) / (B.filter P).card := by
  classical
  have hn (x : Ω) : (if P x then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) =
      (if x ∈ B.filter P then (if x ∈ B then 1 / (B.card : ℝ) else 0) * f x else 0) := by
    by_cases hx : x ∈ B <;> by_cases hp : P x <;> simp [hx,hp]
  have hd (x : Ω) : (if P x then (if x ∈ B then 1 / (B.card : ℝ) else 0) else 0) =
      (if x ∈ B.filter P then (if x ∈ B then 1 / (B.card : ℝ) else 0) else 0) := by
    by_cases hx : x ∈ B <;> by_cases hp : P x <;> simp [hx,hp]
  simp_rw [hn,hd]
  exact conditioned_uniform_bank_average (B.filter P) B (Finset.filter_subset _ _) f
end BinaryAdjacencyRank
