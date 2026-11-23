module
public import BinaryAdjacencyRank.ConditionalRowAtomComparison
public import BinaryAdjacencyRank.PhysicalBinaryLaw
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
/-- Literal physical candidate atom probabilities have the source relative
upper estimate, and the zero-exceptional-dimension case has its lower estimate.
Repeated physical labels are retained in every numerator. -/
theorem physical_conditional_row_atom_comparison {Ω I R V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (F : Ω → sumZeroRowSpace (I := I) (E := R)) (A : Finset Ω) (hA : A.Nonempty)
    (φ : Module.Dual (ZMod 2) R →ₗ[ZMod 2] V) (S : Finset V)
    (hT : ∀ w, φ w ∈ S+S → w ∈ T)
    (a : I → V → ℝ) (χ : V → ℝ) (δ M Z ε : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hZ : 0 < Z)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : V, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hexact : ∀ ψ : I → Module.Dual (ZMod 2) R,
      |binaryFourier F A (rowTestMap ψ)| = |∑ ξ : V, χ ξ*∏ i, a i (ξ+φ (ψ i))|/Z)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∀ x, ((A.filter (fun ω => F ω = x)).card : ℝ)/A.card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((A.filter (fun ω => F ω = x)).card : ℝ)/A.card) := by
  have hh := conditional_row_fourier_atom_comparison T (physicalBinaryLaw F A)
    (physicalBinaryLaw_nonneg F A) (sum_physicalBinaryLaw F A hA) φ S hT a χ δ M Z ε
    hδ hδ₁ hM hZ hχ ha hsmallfreq hmoment
    (fun ψ => by rw [physicalBinaryLaw_fourier]; exact hexact ψ) hsmall hbudget
  intro x
  have hprob : physicalBinaryLaw F A x = ((A.filter (fun ω => F ω = x)).card : ℝ)/A.card := by
    unfold physicalBinaryLaw
    apply congrArg (fun B : Finset Ω => (B.card : ℝ)/A.card)
    ext ω
    simp only [Finset.mem_filter]
  constructor
  · rw [← hprob]
    exact (hh x).1
  · intro hw
    have herr := (hh x).2 hw
    have hc : (0 : ℝ) < Fintype.card (sumZeroRowSpace (I := I) (E := R)) := by
      exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ hc).mpr
    have hlo := (abs_le.mp herr).1
    rw [← hprob]
    nlinarith only [hlo]
end BinaryAdjacencyRank
