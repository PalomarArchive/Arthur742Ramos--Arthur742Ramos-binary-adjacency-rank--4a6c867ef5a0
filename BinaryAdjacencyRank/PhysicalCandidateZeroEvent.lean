module
public import BinaryAdjacencyRank.CandidateAtomComparison
public import BinaryAdjacencyRank.WeightSphereGap
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Physical single/pair atom comparisons and actual candidate dimension
averages give a uniform rare-event replacement bound on the row sample. -/
theorem physical_candidate_zero_event_bound {Ω C A : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype A] [Nonempty A]
    (S : Finset Ω) (hS : S.Nonempty) (ν : C → ℝ)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (F : Ω → C → A) (w : C → ℕ) (wpair : C → C → ℕ) (ell : ℕ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η)
    (hpositive : (∑ c : C, if 0 < w c then ν c else 0) ≤ η)
    (hsingle : ∀ c, w c = 0 → ∀ a,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((S.filter (fun ω => F ω c = a)).card : ℝ)/S.card)
    (hpair : ∀ c c' a b,
      ((S.filter (fun ω => F ω c = a ∧ F ω c' = b)).card : ℝ)/S.card ≤
        (1+ε)*(2 : ℝ)^(wpair c c'*(ell-1))/(Fintype.card A : ℝ)^2)
    (hmoment : (∑ c : C, ∑ c' : C, ν c*ν c'*(2 : ℝ)^(wpair c c'*(ell-1))) ≤ 1+η)
    (P : Finset A) (hP : P.Nonempty) :
    ((S.filter (fun ω => ¬∃ c : C, 0 < ν c ∧ F ω c ∈ P)).card : ℝ)/S.card ≤
      3*(ε+η+ε*η) := by
  classical
  let μ : Ω → ℝ := fun ω => if ω ∈ S then 1/(S.card : ℝ) else 0
  have hμ (ω : Ω) : 0 ≤ μ ω := by dsimp only [μ]; split_ifs <;> positivity
  have hgood : 1-η ≤ ∑ c : C, if w c = 0 then ν c else 0 := by
    have he : (∑ c : C, if w c = 0 then ν c else 0)+
        (∑ c : C, if 0 < w c then ν c else 0) = 1 := by
      rw [← Finset.sum_add_distrib,← hνmass]
      apply Finset.sum_congr rfl
      intro c _
      by_cases h : w c = 0
      · simp [h]
      · have hp : 0 < w c := by omega
        simp only [h,hp,ite_false,ite_true,zero_add]
    linarith only [he,hpositive]
  have heqgood : (∑ c : C, @ite ℝ (w c = 0) (Classical.propDecidable _) (ν c) 0) =
      (∑ c : C, if w c = 0 then ν c else 0) := by
    apply Finset.sum_congr rfl
    intro c _
    exact (ite_eq_ite _ _ _).mpr trivial
  have hgood' : 1-η ≤ ∑ c : C, @ite ℝ (w c = 0) (Classical.propDecidable _) (ν c) 0 := by
    rw [heqgood]
    exact hgood
  have hbound := candidate_zero_event_of_atom_comparisons μ ν F P hP hμ (uniform_bank_mass S hS)
    hν hνmass (fun c => w c = 0) (fun c c' => (2 : ℝ)^(wpair c c'*(ell-1))) ε η
    hε hε₁ hη hgood' (by
      intro c hc a _ha
      rw [uniform_bank_image_atom]
      exact hsingle c hc a) (by
      intro c c' a b
      rw [uniform_bank_event_mass]
      exact hpair c c' a b) hmoment
  have hzero (ω : Ω) : (∑ c : C, if F ω c ∈ P then ν c else 0) = 0 ↔
      ¬∃ c : C, 0 < ν c ∧ F ω c ∈ P := by
    constructor
    · intro hz ⟨c,hc,hmem⟩
      have hh := Finset.single_le_sum (f := fun c => if F ω c ∈ P then ν c else 0)
        (fun c _ => by split_ifs; exact hν c; rfl) (Finset.mem_univ c)
      rw [if_pos hmem,hz] at hh
      exact not_le_of_gt hc hh
    · intro hnone
      apply Finset.sum_eq_zero
      intro c _
      by_cases hmem : F ω c ∈ P
      · rw [if_pos hmem]
        apply le_antisymm _ (hν c)
        apply le_of_not_gt
        intro hc
        exact hnone ⟨c,hc,hmem⟩
      · rw [if_neg hmem]
  simp only [hzero] at hbound
  rw [uniform_bank_event_mass] at hbound
  exact hbound
end BinaryAdjacencyRank
