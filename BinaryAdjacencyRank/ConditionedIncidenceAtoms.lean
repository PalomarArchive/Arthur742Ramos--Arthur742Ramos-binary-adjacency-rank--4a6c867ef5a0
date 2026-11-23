module
public import BinaryAdjacencyRank.RowCharacterPushforward
public import BinaryAdjacencyRank.PhysicalCandidateAtomComparison
public import BinaryAdjacencyRank.BankFourierTransfer
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The actual independent physical row banks, conditioned on their label
sum and mapped to incidence variations, satisfy the relative atom bounds.
The Fourier quotient and its positive normalizer are derived explicitly. -/
theorem exists_conditioned_incidence_atom_chart {I E R : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i) (hx₀ : (∑ i, f i (x₀ i)) = v)
    (A : E →ₗ[ZMod 2] R)
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) R)) [Fintype T]
    (S : Finset (Module.Dual (ZMod 2) E))
    (hT : ∀ w, w.comp A ∈ S+S → w ∈ T)
    (δ M Z ε : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card E : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |binaryFourier (f i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (f i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) E) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε) :
    ∃ G : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R),
      (∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
        ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))) ∧
      ∀ y, ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
            (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card) := by
  classical
  let B := Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)
  have hB : B.Nonempty := ⟨x₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx₀⟩⟩
  have hZ : 0 < Z := by
    rw [hZdef]
    exact div_pos (mul_pos (by exact_mod_cast Fintype.card_pos)
      (by exact_mod_cast hB.card_pos)) (by exact_mod_cast Fintype.card_pos)
  obtain ⟨u,hu⟩ := exists_conditioned_row_coordinates f v x₀ hx₀
  obtain ⟨P,hP⟩ := exists_sumZero_row_map (I := I) A
  let G := fun x => P (u x)
  let φ : Module.Dual (ZMod 2) R →ₗ[ZMod 2] Module.Dual (ZMod 2) E := A.dualMap
  have hexact (ψ : I → Module.Dual (ZMod 2) R) :
      |binaryFourier G B (rowTestMap ψ)| =
        |∑ ξ : Module.Dual (ZMod 2) E, binarySign (ξ v)*
          ∏ i, binaryFourier (f i) Finset.univ (ξ+φ (ψ i))|/Z := by
    have hh := conditioned_incidence_character_quotient_abs f v x₀ hB u hu A P hP ψ
    rw [abs_div,← hZdef,abs_of_pos hZ] at hh
    have haeq (i : I) (ξ : Module.Dual (ZMod 2) E) :
        binaryFourier (f i) Finset.univ ξ = (∑ x : X i, binarySign (ξ (f i x)))/(Fintype.card (X i) : ℝ) := rfl
    have hφeq (t : Module.Dual (ZMod 2) R) : φ t = t.comp A := rfl
    simpa only [G,B,haeq,hφeq] using hh
  have hatoms := physical_conditional_row_atom_comparison T G B hB φ S hT
    (fun i ξ => binaryFourier (f i) Finset.univ ξ) (fun ξ => binarySign (ξ v)) δ M Z ε
    hδ hδ₁ hM hZ (fun ξ => (binarySign_abs _).le)
    (fun i ξ => binaryFourier_abs_le_one (f i) Finset.univ Finset.univ_nonempty ξ) hsmallfreq hmoment hexact hsmall hbudget
  refine ⟨G,?_,?_⟩
  · intro x hx i
    rw [hP,hu x hx i]
  · intro y
    have hf : B.filter (fun x => G x = y) =
        Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y) := by
      ext x
      simp only [B,Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [hf] using hatoms y
end BinaryAdjacencyRank
