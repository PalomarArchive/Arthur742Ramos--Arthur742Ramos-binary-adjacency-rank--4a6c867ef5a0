module
public import BinaryAdjacencyRank.BinaryInflationMoment
public import BinaryAdjacencyRank.SupportedCandidateZeroEvent
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The two actual exceptional-dimension tails and physical atom bounds
imply the finite rare-event conclusion of Lemma 5, uniformly for every
nonempty nominal event. -/
theorem supported_candidate_zero_event_of_dimension_tails {Ω C A : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype A] [Nonempty A]
    (S : Finset Ω) (hS : S.Nonempty) (ν : C → ℝ)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (F : Ω → C → A) (w : C → ℕ) (wpair : C → C → ℕ) (ell d q₀ : ℕ)
    (ε H β c z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hW : ∀ a b, wpair a b ≤ d)
    (ht : 0 ≤ ((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ β-((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z) (hcost : (((ell-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : H-(β-((ell-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (hpositive : (∑ a : C, if 0 < w a then ν a else 0) ≤ Real.exp (-c*z))
    (hpairpositive : (∑ a : C, ∑ b : C, if 0 < wpair a b then ν a*ν b else 0) ≤ Real.exp (-c*z))
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ a : C, ∑ b : C, if q ≤ wpair a b then ν a*ν b else 0) ≤ Real.exp (H-β*q))
    (hsingle : ∀ a, 0 < ν a → w a = 0 → ∀ x,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((S.filter (fun ω => F ω a = x)).card : ℝ)/S.card)
    (hpair : ∀ a b, 0 < ν a → 0 < ν b → ∀ x y,
      ((S.filter (fun ω => F ω a = x ∧ F ω b = y)).card : ℝ)/S.card ≤
        (1+ε)*(2 : ℝ)^(wpair a b*(ell-1))/(Fintype.card A : ℝ)^2)
    (P : Finset A) (hP : P.Nonempty) :
    ((S.filter (fun ω => ¬∃ a : C, 0 < ν a ∧ F ω a ∈ P)).card : ℝ)/S.card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  classical
  let μ : C × C → ℝ := fun ab => ν ab.1*ν ab.2
  let W : C × C → ℕ := fun ab => wpair ab.1 ab.2
  have hμ (ab : C × C) : 0 ≤ μ ab := mul_nonneg (hν _) (hν _)
  have hmass : ∑ ab : C × C, μ ab = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only [μ]
    simp_rw [← Finset.mul_sum,hνmass,mul_one]
    exact hνmass
  have hp : (∑ ab : C × C, if 0 < W ab then μ ab else 0) ≤ Real.exp (-c*z) := by
    simpa only [Fintype.sum_prod_type,W,μ] using hpairpositive
  have hlarge (q : ℕ) (hq : q₀ < q) :
      (∑ ab : C × C, if q ≤ W ab then μ ab else 0) ≤ Real.exp (H-β*q) := by
    simpa only [Fintype.sum_prod_type,W,μ] using htail q hq
  have hmoment := exceptional_exponential_moment_bound μ W hμ d q₀ (fun ab => hW _ _)
    (((ell-1 : ℕ) : ℝ)*Real.log 2) H β c z ht hdecay hcz hcost hcut hp hlarge
  have hinflation := binary_inflation_moment_from_exceptional μ W hμ hmass ell
    (Real.exp (-c*z/2)) hmoment
  have hpairmoment : (∑ a : C, ∑ b : C, ν a*ν b*(2 : ℝ)^(wpair a b*(ell-1))) ≤
      1+Real.exp (-c*z/2) := by
    simpa only [Fintype.sum_prod_type,W,μ] using hinflation
  have hpositive' : (∑ a : C, if 0 < w a then ν a else 0) ≤ Real.exp (-c*z/2) :=
    hpositive.trans (Real.exp_le_exp.mpr (by linarith only [hcz]))
  exact physical_candidate_zero_event_on_support S hS ν hν hνmass F w wpair ell ε (Real.exp (-c*z/2))
    hε hε₁ (Real.exp_pos _).le hpositive' hsingle hpair hpairmoment P hP
end BinaryAdjacencyRank
