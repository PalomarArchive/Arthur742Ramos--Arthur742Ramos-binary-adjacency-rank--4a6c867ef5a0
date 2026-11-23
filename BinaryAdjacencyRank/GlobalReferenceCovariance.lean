module
public import BinaryAdjacencyRank.ReferencePushforwardLaws
public import BinaryAdjacencyRank.FiniteCovarianceTransfer
public import BinaryAdjacencyRank.RandomGroupDegreeVariance
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A relative comparison on an actual exposed marginal controls the
covariance in the one global reference law. The pushed law's positivity
and normalization follow internally from that global law. -/
theorem global_covariance_bound_of_exposed_marginal {C A : Type*} [Fintype C] [Fintype A]
    (ν : C → ℝ) (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c=1)
    (expose : C → A) (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a) (hmass : ∑ a, μ a=1)
    (f g : A → ℝ) (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) (hg : ∀ a, 0 ≤ g a ∧ g a ≤ 1)
    (ρ σ : ℝ)
    (hdensity : ∀ a, |(∑ c, if expose c=a then ν c else 0)-μ a| ≤ ρ*μ a)
    (hcov : |(∑ a, μ a*f a*g a)-(∑ a, μ a*f a)*(∑ a, μ a*g a)| ≤ σ) :
    |(∑ c, ν c*f (expose c)*g (expose c))-
      (∑ c, ν c*f (expose c))*(∑ c, ν c*g (expose c))| ≤ σ+3*ρ := by
  classical
  let pushed : A → ℝ := fun a => ∑ c, if expose c=a then ν c else 0
  have hpush (a : A) : 0 ≤ pushed a := Finset.sum_nonneg (fun c _ => by split_ifs; exact hν c; rfl)
  have hpushmass : ∑ a, pushed a=1 := by
    have hh := finite_pushforward_expectation ν expose (fun _ => (1:ℝ))
    simp only [mul_one] at hh
    exact hh.symm.trans hνmass
  rw [finite_pushforward_covariance_identity]
  exact finite_covariance_bound_of_density μ pushed f g hμ hpush hmass hpushmass hf hg ρ σ hdensity hcov

/-- Three-position shared-edge and four-position disjoint-edge estimates
cover every pair of distinct undirected edges, including both orientations
and zero loops. These are the exact hypotheses of the group variance bound. -/
theorem edge_covariance_bound_of_distinct_blocks {Ω I : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (edge : I → I → Ω → ℝ) (σ : ℝ) (hσ : 0 ≤ σ)
    (hsym : ∀ a b ω, edge a b ω=edge b a ω) (hzero : ∀ a ω, edge a a ω=0)
    (hshared : ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      |(∑ ω, μ ω*edge a b ω*edge a c ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge a c ω)| ≤ σ)
    (hdisjoint : ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ ω, μ ω*edge a b ω*edge c d ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge c d ω)| ≤ σ) :
    ∀ a b c d, ¬((c=a ∧ d=b) ∨ (c=b ∧ d=a)) →
      |(∑ ω, μ ω*edge a b ω*edge c d ω)-
        (∑ ω, μ ω*edge a b ω)*(∑ ω, μ ω*edge c d ω)| ≤ σ := by
  intro a b c d hneq
  by_cases hab : a=b
  · subst b
    simpa only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,abs_zero] using hσ
  by_cases hcd : c=d
  · subst d
    simpa only [hzero,mul_zero,Finset.sum_const_zero,sub_zero,abs_zero] using hσ
  by_cases hac : a=c
  · subst c
    exact hshared a b d hab hcd (by intro h; exact hneq (Or.inl ⟨rfl,h.symm⟩))
  by_cases had : a=d
  · subst d
    have hbc : b ≠ c := by intro h; exact hneq (Or.inr ⟨h.symm,rfl⟩)
    simpa only [hsym c a] using hshared a b c hab (Ne.symm hcd) hbc
  by_cases hbc : b=c
  · subst c
    simpa only [hsym a b] using hshared b a d (Ne.symm hab) hcd had
  by_cases hbd : b=d
  · subst d
    simpa only [hsym a b,hsym c b] using hshared b a c (Ne.symm hab) (Ne.symm hcd) hac
  exact hdisjoint a b c d hab hac had hbc hbd hcd

/-- The physical group-degree variance follows from only three- and
four-position covariance estimates on the same reference configuration.
Reverse orientations and loops are handled internally. -/
theorem finite_random_group_degree_variance_of_distinct_blocks {Ω I : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω=1)
    (G : Ω → SimpleGraph I) (S : Finset I) (σ : ℝ) (hσ : 0 ≤ σ)
    (hshared : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c →
      |(∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0)*(if (G ω).Adj a c then 1 else 0))-
        (∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0))*
        (∑ ω, μ ω*(if (G ω).Adj a c then 1 else 0))| ≤ σ)
    (hdisjoint : ∀ a b c d : I, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      |(∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0)*(if (G ω).Adj c d then 1 else 0))-
        (∑ ω, μ ω*(if (G ω).Adj a b then 1 else 0))*
        (∑ ω, μ ω*(if (G ω).Adj c d then 1 else 0))| ≤ σ) :
    (∑ ω, μ ω*((∑ i ∈ S, ((G ω).degree i:ℝ))-
      (∑ y, μ y*(∑ i ∈ S, ((G y).degree i:ℝ))))^2) ≤
        2*(S.card:ℝ)*Fintype.card I+((S.card:ℝ)*Fintype.card I)^2*σ := by
  classical
  let edge := fun a b ω => if (G ω).Adj a b then (1:ℝ) else 0
  have hsym (a b : I) (ω : Ω) : edge a b ω=edge b a ω := by
    dsimp only [edge]
    simp only [(G ω).adj_comm a b]
  have hzero (a : I) (ω : Ω) : edge a a ω=0 := by simp [edge]
  have hcov := edge_covariance_bound_of_distinct_blocks μ edge σ hσ hsym hzero hshared hdisjoint
  exact finite_random_group_degree_variance μ hμ hmass G S
    (fun e ω => edge e.1.val e.2 ω) (fun _ _ => rfl) σ hσ
    (fun e f hneq => hcov e.1.val e.2 f.1.val f.2 hneq)
end BinaryAdjacencyRank
