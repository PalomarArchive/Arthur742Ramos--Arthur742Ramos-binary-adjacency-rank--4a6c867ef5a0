module

public import BinaryAdjacencyRank.RareEventMoments
public import BinaryAdjacencyRank.FourierAtomBounds

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An event's physical mass is the sum of its atom masses. -/
theorem finite_event_mass_eq_sum_atoms {R A : Type*} [Fintype R] [DecidableEq A]
    (μ : R → ℝ) (T : R → A) (P : Finset A) :
    (∑ r : R, if T r ∈ P then μ r else 0) =
      ∑ a ∈ P, ∑ r : R, if T r = a then μ r else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : T r ∈ P
  · simp [h, Finset.sum_ite_eq', eq_comm]
  · simp [h, Finset.sum_ite_eq', eq_comm]

/-- The first candidate moment is a genuine interchange of the physical
row law and the candidate law; labels and incidence matrices may repeat. -/
theorem candidate_first_moment_identity {R C A : Type*} [Fintype R] [Fintype C] [DecidableEq A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A) :
    (∑ r : R, μ r * (∑ c : C, if T r c ∈ P then ν c else 0)) =
      ∑ c : C, ν c * (∑ r : R, if T r c ∈ P then μ r else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  apply Finset.sum_congr rfl
  intro r hr
  split_ifs <;> ring

/-- Squaring the conditional success probability draws two independent
candidates against the same row tuple, exactly as required for Lemma 5. -/
theorem candidate_second_moment_identity {R C A : Type*} [Fintype R] [Fintype C] [DecidableEq A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A) :
    (∑ r : R, μ r * (∑ c : C, if T r c ∈ P then ν c else 0) ^ 2) =
      ∑ c : C, ∑ c' : C, (ν c * ν c') *
        (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0) := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c' hc'
  apply Finset.sum_congr rfl
  intro r hr
  by_cases h : T r c ∈ P <;> by_cases h' : T r c' ∈ P <;> simp [h, h'] <;> ring

/-- Single-candidate lower bounds on all but η of the candidate mass,
and averaged pair upper bounds, imply the relative moments uniformly for
arbitrarily small positive target probability. -/
theorem candidate_relative_moment_bounds {R C A : Type*} [Fintype R] [Fintype C] [DecidableEq A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A)
    (hμ : ∀ r, 0 ≤ μ r) (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (good : C → Prop) (p ε η : ℝ) (hp : 0 ≤ p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hη : 0 ≤ η) (hgood : 1 - η ≤ ∑ c : C, if good c then ν c else 0)
    (hfirst : ∀ c, good c → (1 - ε) * p ≤ ∑ r : R, if T r c ∈ P then μ r else 0)
    (hsecond : (∑ c : C, ∑ c' : C, ν c * ν c' *
      (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0)) ≤ (1 + ε) * (1 + η) * p ^ 2) :
    (1 - (ε + η + ε * η)) * p ≤
      ∑ r : R, μ r * (∑ c : C, if T r c ∈ P then ν c else 0) ∧
    (∑ r : R, μ r * (∑ c : C, if T r c ∈ P then ν c else 0) ^ 2) ≤
      (1 + (ε + η + ε * η)) * p ^ 2 := by
  have hbase : 0 ≤ (1 - ε) * p := mul_nonneg (by linarith only [hε₁]) hp
  have hpoint : ∀ c : C, (if good c then ν c else 0) * ((1 - ε) * p) ≤
      ν c * (∑ r : R, if T r c ∈ P then μ r else 0) := by
    intro c
    by_cases hc : good c
    · simp only [hc, ite_true]
      exact mul_le_mul_of_nonneg_left (hfirst c hc) (hν c)
    · simp only [hc, ite_false, zero_mul]
      exact mul_nonneg (hν c) (Finset.sum_nonneg (fun r _ => by split_ifs; exact hμ r; rfl))
  have hh := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset C)) => hpoint c)
  rw [← Finset.sum_mul] at hh
  have hgood' := mul_le_mul_of_nonneg_right hgood hbase
  have hnegative : (1 - (ε + η + ε * η)) * p ≤ (1 - η) * ((1 - ε) * p) := by
    have hh' := mul_nonneg (mul_nonneg hε hη) hp
    nlinarith only [hh']
  refine ⟨?_, ?_⟩
  · rw [candidate_first_moment_identity]
    exact hnegative.trans (hgood'.trans hh)
  · rw [candidate_second_moment_identity]
    nlinarith only [hsecond]

/-- The one/two-candidate moment comparison implies the desired physical
zero-event estimate without imposing any lower bound on the nominal event. -/
theorem candidate_zero_event_bound {R C A : Type*} [Fintype R] [Fintype C] [DecidableEq A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A)
    (hμ : ∀ r, 0 ≤ μ r) (hμmass : ∑ r, μ r = 1)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (good : C → Prop) (p ε η : ℝ) (hp : 0 < p) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hη : 0 ≤ η) (hgood : 1 - η ≤ ∑ c : C, if good c then ν c else 0)
    (hfirst : ∀ c, good c → (1 - ε) * p ≤ ∑ r : R, if T r c ∈ P then μ r else 0)
    (hsecond : (∑ c : C, ∑ c' : C, ν c * ν c' *
      (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0)) ≤ (1 + ε) * (1 + η) * p ^ 2) :
    (∑ r : R, if (∑ c : C, if T r c ∈ P then ν c else 0) = 0 then μ r else 0) ≤
      3 * (ε + η + ε * η) := by
  obtain ⟨h₁, h₂⟩ := candidate_relative_moment_bounds μ ν T P hμ hν hνmass good
    p ε η hp.le hε hε₁ hη hgood hfirst hsecond
  exact zero_event_mass_le_of_relative_moments μ
    (fun r => ∑ c : C, if T r c ∈ P then ν c else 0) hμ hμmass p (ε + η + ε * η) hp h₁ h₂

end BinaryAdjacencyRank
