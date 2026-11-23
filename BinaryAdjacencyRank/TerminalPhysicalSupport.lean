module
public import BinaryAdjacencyRank.TerminalCandidateLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A positive terminal candidate belongs to the actual terminal class
and uses a positive physical coordinate at every packet position. -/
theorem positive_terminal_candidate_support (m : ℕ) {Ω : Type*} [Fintype Ω]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ)
    (hν : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (ω : Fin m → Ω) (hω : 0 < ν ω) :
    ω ∈ T ∧ ∀ j, 0 < μ j (ω j) := by
  classical
  have hmem : ω ∈ T := by
    by_contra hh
    rw [hν,if_neg hh] at hω
    exact (lt_irrefl 0) hω
  refine ⟨hmem,?_⟩
  intro j
  apply lt_of_le_of_ne (hμ j (ω j))
  intro hh
  have hz : (∏ k, μ k (ω k)) = 0 := Finset.prod_eq_zero (f := fun k => μ k (ω k))
    (Finset.mem_univ j) hh.symm
  rw [hν,if_pos hmem,hz,zero_div] at hω
  exact (lt_irrefl 0) hω

/-- For the actual uniform positional banks, positive terminal mass
retains membership in every original physical bank and in the class. -/
theorem positive_terminal_uniform_bank_support (m : ℕ) {Ω : Type*} [Fintype Ω]
    (banks : Fin m → Finset Ω) (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ)
    (hν : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, if ω j ∈ banks j then (1 : ℝ)/(banks j).card else 0)/
        (∑ η ∈ T, ∏ j, if η j ∈ banks j then (1 : ℝ)/(banks j).card else 0) else 0)
    (ω : Fin m → Ω) (hω : 0 < ν ω) :
    ω ∈ T ∧ ∀ j, ω j ∈ banks j := by
  classical
  obtain ⟨hmem,hcoords⟩ := positive_terminal_candidate_support m
    (fun j x => if x ∈ banks j then (1 : ℝ)/(banks j).card else 0)
    (fun j x => by split_ifs <;> positivity) T ν hν ω hω
  refine ⟨hmem,?_⟩
  intro j
  by_contra hh
  have hp := hcoords j
  rw [if_neg hh] at hp
  exact (lt_irrefl 0) hp
end BinaryAdjacencyRank
