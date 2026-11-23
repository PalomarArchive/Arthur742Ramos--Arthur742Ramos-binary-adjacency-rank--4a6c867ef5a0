module
public import BinaryAdjacencyRank.RowMajorityAtomComparison
public import BinaryAdjacencyRank.UniformMajorityProduct
public import BinaryAdjacencyRank.NoMajorityFourierBound
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The conditional Fourier formula, protected spectral cosets and physical
row moments give the complete deterministic candidate atom comparison. -/
theorem conditional_row_fourier_atom_comparison {I R V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (μ : sumZeroRowSpace (I := I) (E := R) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (φ : Module.Dual (ZMod 2) R →ₗ[ZMod 2] V) (S : Finset V)
    (hT : ∀ w, φ w ∈ S+S → w ∈ T)
    (a : I → V → ℝ) (χ : V → ℝ) (δ M Z ε : ℝ)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M) (hZ : 0 < Z)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : V, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hexact : ∀ ψ : I → Module.Dual (ZMod 2) R,
      |∑ x, μ x*binarySign (rowTestMap ψ x)| = |∑ ξ : V, χ ξ*∏ i, a i (ξ+φ (ψ i))|/Z)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∀ x, μ x ≤ (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
        Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        |(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)*μ x-1| ≤ ε) := by
  apply row_majority_atom_comparison (I := I) (E := R) T μ hμ hmass (M/Z) δ
    ((Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ε
    (div_nonneg hM hZ.le) hδ (by positivity) hsmall hbudget
  · intro ψ hNo
    rw [hexact ψ]
    exact div_le_div_of_nonneg_right
      (no_majority_frequency_product_bound φ S T hT ψ hNo a χ δ hδ hδ₁ hχ ha hsmallfreq) hZ.le
  · intro ψ v hMaj _hpositive
    rw [hexact ψ]
    have hh := uniform_spectral_majority_product_bound φ S T hT ψ v hMaj a χ δ M hδ hδ₁ hχ ha hsmallfreq hmoment
    calc
      _ ≤ (M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+
          (Fintype.card V : ℝ)*δ^(Fintype.card I-Fintype.card I/2))/Z :=
        div_le_div_of_nonneg_right hh hZ.le
      _ = _ := by ring
end BinaryAdjacencyRank
