module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite weighted union bound selects one outcome avoiding all bad
sets when their total mass budget is strictly below one. -/
theorem exists_finite_weighted_simultaneous_good {Ω K : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (S : Finset K) (bad : K → Finset Ω) (δ : K → ℝ)
    (hbad : ∀ k ∈ S, (∑ x ∈ bad k, μ x) ≤ δ k) (hsmall : (∑ k ∈ S, δ k) < 1) :
    ∃ x : Ω, ∀ k ∈ S, x ∉ bad k := by
  classical
  by_contra hnone
  push Not at hnone
  have hpoint (x : Ω) : μ x ≤ ∑ k ∈ S, if x ∈ bad k then μ x else 0 := by
    obtain ⟨k, hk, hxbad⟩ := hnone x
    have hh := Finset.single_le_sum (f := fun k => if x ∈ bad k then μ x else 0)
      (fun k _ => by split_ifs; exact hμ x; rfl) hk
    simpa only [hxbad, ite_true] using hh
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  rw [hmass, Finset.sum_comm] at hh
  have heq (k : K) : (∑ x : Ω, if x ∈ bad k then μ x else 0) = ∑ x ∈ bad k, μ x := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    simp
  simp_rw [heq] at hh
  have hsum := Finset.sum_le_sum hbad
  linarith only [hh, hsum, hsmall]

end BinaryAdjacencyRank
