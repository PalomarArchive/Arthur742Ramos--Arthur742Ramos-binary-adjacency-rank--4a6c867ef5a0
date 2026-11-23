module
public import BinaryAdjacencyRank.ConditionedIncidenceAtoms
public import BinaryAdjacencyRank.PairedRowDomain
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The same conditioned physical row sample supplies the joint atom bound
for two actual incidence maps. Its denominator is exactly the square of the
single nominal row-domain cardinality. -/
theorem conditioned_incidence_pair_atom_bound {I E R : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
    [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    [AddCommGroup R] [Module (ZMod 2) R] [FiniteDimensional (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (v : E) (x₀ : ∀ i, X i) (hx₀ : (∑ i, f i (x₀ i)) = v)
    (A B : E →ₗ[ZMod 2] R)
    (G H : (∀ i, X i) → sumZeroRowSpace (I := I) (E := R))
    (offsetG offsetH : sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (G x).val i = A (f i (x i)-f i (x₀ i))+offsetG.val i)
    (hH : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v),
      ∀ i, (H x).val i = B (f i (x i)-f i (x₀ i))+offsetH.val i)
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) (R × R))) [Fintype T]
    (S : Finset (Module.Dual (ZMod 2) E))
    (hT : ∀ w, w.comp (A.prod B) ∈ S+S → w ∈ T)
    (δ M Z ε : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card E : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S → |binaryFourier (f i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (f i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hsmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) E) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (y y' : sumZeroRowSpace (I := I) (E := R)) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, f i (x i)) = v ∧ G x = y ∧ H x = y')).card : ℝ)/
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)^2 := by
  classical
  obtain ⟨J,hJ,hatoms⟩ := exists_conditioned_incidence_atom_chart f v x₀ hx₀ (A.prod B) T S hT
    δ M Z ε hδ hδ₁ hM hZdef hsmallfreq hmoment hsmall hbudget
  obtain ⟨e,he⟩ := exists_sum_zero_row_product_equiv (I := I) (E := R) (F := R)
  let C := Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)
  have hid (x : ∀ i, X i) (hx : x ∈ C) : e (G x-offsetG,H x-offsetH) = J x := by
    apply Subtype.ext
    funext i
    rw [he]
    change ((G x).val i-offsetG.val i,(H x).val i-offsetH.val i) = (J x).val i
    rw [hG x hx i,hH x hx i,hJ x hx i,add_sub_cancel_right,add_sub_cancel_right]
    rfl
  have hbound (b : sumZeroRowSpace (I := I) (E := R × R)) :
      ((C.filter (fun x => e (G x-offsetG,H x-offsetH) = b)).card : ℝ)/C.card ≤
        (2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)/
          Fintype.card (sumZeroRowSpace (I := I) (E := R × R)) := by
    apply le_of_eq_of_le ?_ (hatoms b).1
    apply congrArg₂ (fun (D U : Finset (∀ i, X i)) => (D.card : ℝ)/U.card)
    · ext x
      simp only [Finset.mem_filter,C,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hx,hh⟩
        exact ⟨hx,by rwa [← hid x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)]⟩
      · rintro ⟨hx,hh⟩
        exact ⟨hx,by rwa [hid x (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)]⟩
    · ext x
      simp only [C,Finset.mem_filter]
  have hh := physical_pair_chart_atom_bound e.toEquiv C (fun x => G x-offsetG) (fun x => H x-offsetH)
    ((2 : ℝ)^(Module.finrank (ZMod 2) T*(Fintype.card I-1))*(1+ε)) (fun b => by
      apply le_of_eq_of_le ?_ (hbound b)
      apply congrArg (fun D : Finset (∀ i, X i) => (D.card : ℝ)/C.card)
      ext x
      simp only [Finset.mem_filter]
      rfl) (y-offsetG) (y'-offsetH)
  apply le_of_eq_of_le ?_ hh
  apply congrArg₂ (fun (D U : Finset (∀ i, X i)) => (D.card : ℝ)/U.card)
  · ext x
    simp only [Finset.mem_filter,C,Finset.mem_univ,true_and,sub_left_inj]
  · ext x
    simp only [Finset.mem_filter,C]
end BinaryAdjacencyRank
