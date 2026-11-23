module
public import BinaryAdjacencyRank.ConditionedIncidenceAtoms
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The atom comparison holds for every physical incidence map with the
specified row evaluations, including an arbitrary fixed affine reference offset. -/
theorem conditioned_incidence_atom_bounds_of_rows {I E R : Type*}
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
    (G : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R))
    (offset : sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))+offset.val i)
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
    ∀ y, ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
          (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R)) ∧
      (Module.finrank (ZMod 2) T = 0 →
        (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
          ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
            (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card) := by
  classical
  obtain ⟨J,hJ,hatoms⟩ := exists_conditioned_incidence_atom_chart f v x₀ hx₀ A T S hT
    δ M Z ε hδ hδ₁ hM hZdef hsmallfreq hmoment hsmall hbudget
  have hid (x : ∀ i, X i)
      (hx : x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)) : G x = J x+offset := by
    apply Subtype.ext
    funext i
    change (G x).val i = (J x).val i+offset.val i
    rw [hG x hx i,hJ x hx i]
  intro y
  have hp : ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y)).card : ℝ)/
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card =
      ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ J x = y-offset)).card : ℝ)/
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card := by
    apply congrArg (fun D : Finset (∀ i, X i) => (D.card : ℝ)/
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card)
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    apply and_congr_right
    intro hx
    simp only [hid x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩),eq_sub_iff_add_eq]
  constructor
  · exact le_of_eq_of_le hp (hatoms (y-offset)).1
  · intro hw
    exact le_of_le_of_eq ((hatoms (y-offset)).2 hw) hp.symm
end BinaryAdjacencyRank
