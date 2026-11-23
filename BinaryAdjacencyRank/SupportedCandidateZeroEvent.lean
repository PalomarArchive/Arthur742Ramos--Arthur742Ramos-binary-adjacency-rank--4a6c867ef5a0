module
public import BinaryAdjacencyRank.PhysicalCandidateZeroEvent
public import BinaryAdjacencyRank.PositiveSupportSums
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Candidate atom bounds are needed only on positive terminal mass.
Values assigned outside that physical support have no effect on replacement. -/
theorem physical_candidate_zero_event_on_support {Ω C A : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype A] [Nonempty A]
    (S : Finset Ω) (hS : S.Nonempty) (ν : C → ℝ)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (F : Ω → C → A) (w : C → ℕ) (wpair : C → C → ℕ) (ell : ℕ)
    (ε η : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η)
    (hpositive : (∑ c : C, if 0 < w c then ν c else 0) ≤ η)
    (hsingle : ∀ c, 0 < ν c → w c = 0 → ∀ a,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((S.filter (fun ω => F ω c = a)).card : ℝ)/S.card)
    (hpair : ∀ c c', 0 < ν c → 0 < ν c' → ∀ a b,
      ((S.filter (fun ω => F ω c = a ∧ F ω c' = b)).card : ℝ)/S.card ≤
        (1+ε)*(2 : ℝ)^(wpair c c'*(ell-1))/(Fintype.card A : ℝ)^2)
    (hmoment : (∑ c : C, ∑ c' : C, ν c*ν c'*(2 : ℝ)^(wpair c c'*(ell-1))) ≤ 1+η)
    (P : Finset A) (hP : P.Nonempty) :
    ((S.filter (fun ω => ¬∃ c : C, 0 < ν c ∧ F ω c ∈ P)).card : ℝ)/S.card ≤
      3*(ε+η+ε*η) := by
  classical
  let C' := {c : C // 0 < ν c}
  let ν' : C' → ℝ := fun c => ν c.val
  let F' : Ω → C' → A := fun ω c => F ω c.val
  let w' : C' → ℕ := fun c => w c.val
  let wp' : C' → C' → ℕ := fun c d => wpair c.val d.val
  have hmass : ∑ c : C', ν' c = 1 := by
    calc
      _ = ∑ c : C, ν c := sum_positive_support_eq ν hν ν (fun c hc => hc)
      _ = 1 := hνmass
  have hpositive' : (∑ c : C', if 0 < w' c then ν' c else 0) ≤ η := by
    have he := sum_positive_support_eq ν hν (fun c => if 0 < w c then ν c else 0)
      (fun c hc => by simp only [hc,ite_self])
    exact he.le.trans hpositive
  have hmoment' : (∑ c : C', ∑ d : C', ν' c*ν' d*(2 : ℝ)^(wp' c d*(ell-1))) ≤ 1+η := by
    have he := double_sum_positive_support_eq ν hν
      (fun c d => ν c*ν d*(2 : ℝ)^(wpair c d*(ell-1)))
      (fun c d hc => by rw [hc,zero_mul,zero_mul])
      (fun c d hd => by rw [hd,mul_zero,zero_mul])
    exact he.le.trans hmoment
  have hh := physical_candidate_zero_event_bound S hS ν' (fun c => hν c.val) hmass F' w' wp' ell
    ε η hε hε₁ hη hpositive'
    (fun c => hsingle c.val c.property)
    (fun c d => hpair c.val d.val c.property d.property) hmoment' P hP
  apply le_of_eq_of_le ?_ hh
  apply congrArg (fun D : Finset Ω => (D.card : ℝ)/S.card)
  ext ω
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h ⟨c,hc,hmem⟩
    exact h ⟨c.val,hc,hmem⟩
  · intro h ⟨c,hc,hmem⟩
    exact h ⟨⟨c,hc⟩,hc,hmem⟩
end BinaryAdjacencyRank
