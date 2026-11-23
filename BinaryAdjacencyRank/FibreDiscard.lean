module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A relative discard bound in every record fibre gives the same global
discard bound, regardless of the number or individual sizes of the fibres. -/
theorem record_fibre_discard_mass_bound {Ω C : Type*} [Fintype Ω] [Fintype C]
    [DecidableEq Ω] [DecidableEq C]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (S : Finset Ω)
    (hmass : (∑ x ∈ S, μ x) ≤ 1) (rec : Ω → C) (R : C → Finset Ω)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hR : ∀ c, (∑ x ∈ R c, μ x) ≤ τ * ∑ x ∈ S.filter (fun x => rec x = c), μ x) :
    (∑ x : Ω, if x ∈ R (rec x) then μ x else 0) ≤ τ := by
  classical
  have hp (x : Ω) : (if x ∈ R (rec x) then μ x else 0) ≤
      ∑ c : C, if x ∈ R c then μ x else 0 := by
    by_cases hx : x ∈ R (rec x)
    · rw [if_pos hx]
      have hh := Finset.single_le_sum (f := fun c => if x ∈ R c then μ x else 0)
        (fun c _ => by split_ifs; exact hμ x; rfl) (Finset.mem_univ (rec x))
      simpa only [hx, ite_true] using hh
    · rw [if_neg hx]
      exact Finset.sum_nonneg (fun c _ => by split_ifs; exact hμ x; rfl)
  calc
    _ ≤ ∑ x : Ω, ∑ c : C, if x ∈ R c then μ x else 0 := Finset.sum_le_sum (fun x _ => hp x)
    _ = ∑ c : C, ∑ x ∈ R c, μ x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    _ ≤ ∑ c : C, τ * ∑ x ∈ S.filter (fun x => rec x = c), μ x :=
      Finset.sum_le_sum (fun c _ => hR c)
    _ = τ * ∑ x ∈ S, μ x := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise S rec μ]
    _ ≤ τ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hmass hτ
end BinaryAdjacencyRank
