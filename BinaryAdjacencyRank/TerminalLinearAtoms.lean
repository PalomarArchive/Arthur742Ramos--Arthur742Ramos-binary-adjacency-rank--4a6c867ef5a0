module
public import BinaryAdjacencyRank.TerminalCandidateLaw
public import BinaryAdjacencyRank.ConditionalEventMass
public import BinaryAdjacencyRank.FiniteConvolutionAtoms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Forgetting the constant bit of an unregistered affine form has exactly
the factor-two cost used in the exceptional-dimension estimate. -/
theorem terminal_linear_atom_bound {Ω A V : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq A] (μ : Ω → ℝ) (T : Finset Ω)
    (f : Ω → V → A) (c : Ω → V → ZMod 2) (K : Set V) (p : ℝ)
    (hT : 0 < ∑ x ∈ T, μ x)
    (hflat : ∀ v, v ∉ K → ∀ a b,
      (∑ x ∈ T, if (f x v, c x v) = (a, b) then μ x else 0) ≤ p * (∑ x ∈ T, μ x))
    (v : V) (hv : v ∉ K) (a : A) :
    (∑ x : Ω, if f x v = a then
      (if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0) else 0) ≤ 2 * p := by
  have hh := finite_marginal_atom_bound
    (fun x => if x ∈ T then μ x / (∑ y ∈ T, μ y) else 0)
    (fun x => f x v) (fun x => c x v) p (by
      intro a b
      exact terminal_candidate_atom_bound μ T (fun x => (f x v, c x v)) p hT (fun ab => hflat v hv ab.1 ab.2) (a,b)) a
  simpa only [ZMod.card, Nat.cast_ofNat] using hh

/-- Two terminal candidates retain the factor-two linear atom bound whenever
one of their two coefficient blocks is unregistered. -/
theorem paired_terminal_linear_atom_bound {Ω Ξ A V W : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Ξ] [DecidableEq Ξ]
    [AddCommGroup A] [DecidableEq A]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (T : Finset Ω) (U : Finset Ξ)
    (hT : 0 < ∑ x ∈ T, μ x) (hU : 0 < ∑ y ∈ U, ν y)
    (f : Ω → V → A) (g : Ξ → W → A)
    (c : Ω → V → ZMod 2) (d : Ξ → W → ZMod 2)
    (K : Set V) (L : Set W) (p : ℝ)
    (hf : ∀ v, v ∉ K → ∀ a b,
      (∑ x ∈ T, if (f x v, c x v) = (a,b) then μ x else 0) ≤ p * (∑ x ∈ T, μ x))
    (hg : ∀ w, w ∉ L → ∀ a b,
      (∑ y ∈ U, if (g y w, d y w) = (a,b) then ν y else 0) ≤ p * (∑ y ∈ U, ν y))
    (v : V) (w : W) (h : v ∉ K ∨ w ∉ L) (a : A) :
    (∑ xy : Ω × Ξ, if f xy.1 v + g xy.2 w = a then
      (if xy.1 ∈ T then μ xy.1 / (∑ x ∈ T, μ x) else 0) *
      (if xy.2 ∈ U then ν xy.2 / (∑ y ∈ U, ν y) else 0) else 0) ≤ 2 * p := by
  obtain ⟨hμ', hμmass⟩ := terminal_candidate_law μ hμ T hT
  obtain ⟨hν', hνmass⟩ := terminal_candidate_law ν hν U hU
  exact paired_unregistered_linear_atom_bound _ _ hμ' hν' hμmass hνmass f g K L (2*p)
    (fun v hv a => terminal_linear_atom_bound μ T f c K p hT hf v hv a)
    (fun w hw a => terminal_linear_atom_bound ν U g d L p hU hg w hw a) v w h a
end BinaryAdjacencyRank
