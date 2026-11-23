module
public import BinaryAdjacencyRank.RowMajorityClassification
public import BinaryAdjacencyRank.MajorityAtomComparison
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Majority/no-majority estimates on actual row tests yield a fully counted
classification of all nonconstant-error Fourier coefficients. -/
theorem exists_counted_row_fourier_classification {I E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    [Fintype (sumZeroRowSpace (I := I) (E := E))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)))]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (μ : sumZeroRowSpace (I := I) (E := E) → ℝ) (M δ e : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hnone : ∀ ψ : I → Module.Dual (ZMod 2) E,
      (∀ v, (Finset.univ.filter (fun i => ψ i-v ∈ T)).card ≤ Fintype.card I/2) →
        |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤ e)
    (hmajor : ∀ (ψ : I → Module.Dual (ZMod 2) E) v,
      Fintype.card I/2 < (Finset.univ.filter (fun i => ψ i-v ∈ T)).card →
      0 < (Finset.univ.filter (fun i => ψ i-v ∉ T)).card →
      |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤
        M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+e) :
    ∃ level : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) → Fin (Fintype.card I+1),
      ((Finset.univ.filter (fun L => level L = 0)).card ≤ 2^(Module.finrank (ZMod 2) T*(Fintype.card I-1))) ∧
      (∀ j : Fin (Fintype.card I),
        (Finset.univ.filter (fun L => level L = j.succ)).card ≤
          (Fintype.card I).choose (j.val+1)*
            2^(Module.finrank (ZMod 2) T*(Fintype.card I-1)+Module.finrank (ZMod 2) E*(j.val+1))) ∧
      ∀ L, level L ≠ 0 → |∑ x, μ x*binarySign (L x)| ≤ M*δ^(level L).val+e := by
  classical
  obtain ⟨repr,level,hrepr,hNo,hMaj,hzero,hcount⟩ := exists_row_majority_character_classification (I := I) (E := E) T
  refine ⟨level,hzero,hcount,?_⟩
  intro L hL
  have hpos : 0 < (level L).val := by
    by_contra h
    have hz : (level L).val = 0 := by omega
    exact hL (Fin.ext hz)
  by_cases hfull : (level L).val = Fintype.card I
  · have hh := hnone (repr L) (hNo L hfull)
    rw [hrepr L] at hh
    exact hh.trans (le_add_of_nonneg_left (mul_nonneg hM (pow_nonneg hδ _)))
  · have hl : (level L).val < Fintype.card I := by have hh := (level L).isLt; omega
    obtain ⟨v,hv,houtside⟩ := hMaj L hl
    have hh := hmajor (repr L) v hv (by omega)
    rw [hrepr L,houtside] at hh
    exact hh

/-- The actual row-test estimates imply the relative atom upper bound,
and zero exceptional dimension implies the two-sided atom estimate. -/
theorem row_majority_atom_comparison {I E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    [Fintype (sumZeroRowSpace (I := I) (E := E))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)))]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (μ : sumZeroRowSpace (I := I) (E := E) → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (M δ e ε : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) E*δ) ≤ 1/2)
    (hbudget : 2*M*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) E*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := E))*e ≤ ε)
    (hnone : ∀ ψ : I → Module.Dual (ZMod 2) E,
      (∀ v, (Finset.univ.filter (fun i => ψ i-v ∈ T)).card ≤ Fintype.card I/2) →
        |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤ e)
    (hmajor : ∀ (ψ : I → Module.Dual (ZMod 2) E) v,
      Fintype.card I/2 < (Finset.univ.filter (fun i => ψ i-v ∈ T)).card →
      0 < (Finset.univ.filter (fun i => ψ i-v ∉ T)).card →
      |∑ x, μ x*binarySign (rowTestMap ψ x)| ≤
        M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+e) :
    ∀ x, μ x ≤ (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
        Fintype.card (sumZeroRowSpace (I := I) (E := E)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        |(Fintype.card (sumZeroRowSpace (I := I) (E := E)) : ℝ)*μ x-1| ≤ ε) := by
  obtain ⟨level,hzero,hcount,hF⟩ := exists_counted_row_fourier_classification (I := I) (E := E) T μ M δ e hM hδ hnone hmajor
  have hz : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤
      (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1)) := by exact_mod_cast hzero
  have hc (j : Fin (Fintype.card I)) :
      ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
        ((Fintype.card I).choose (j.val+1) : ℝ)*
          (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1)+Module.finrank (ZMod 2) E*(j.val+1)) := by
    exact_mod_cast hcount j
  intro x
  constructor
  · exact majority_classified_atom_upper μ hμ hmass (Fintype.card I) (Module.finrank (ZMod 2) E)
      (Module.finrank (ZMod 2) T) level M δ e ε hM hδ he hsmall hz hc hF hbudget x
  · intro hw
    have hz' : ((Finset.univ.filter (fun L => level L = 0)).card : ℝ) ≤ 1 := by
      simpa only [hw,zero_mul,pow_zero] using hz
    have hc' (j : Fin (Fintype.card I)) :
        ((Finset.univ.filter (fun L => level L = j.succ)).card : ℝ) ≤
          ((Fintype.card I).choose (j.val+1) : ℝ)*(2 : ℝ)^(Module.finrank (ZMod 2) E*(j.val+1)) := by
      simpa only [hw,zero_mul,zero_add] using hc j
    exact majority_classified_zero_dimension_atom μ hμ hmass (Fintype.card I) (Module.finrank (ZMod 2) E)
      level M δ e ε hM hδ he hsmall hz' hc' hF hbudget x
end BinaryAdjacencyRank
