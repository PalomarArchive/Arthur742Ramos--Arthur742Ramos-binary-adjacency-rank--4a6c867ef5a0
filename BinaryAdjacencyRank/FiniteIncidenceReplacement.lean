module
public import BinaryAdjacencyRank.ConditionedIncidenceAtomTransfer
public import BinaryAdjacencyRank.ConditionedIncidencePairAtoms
public import BinaryAdjacencyRank.IncidencePhysicalExceptionalSpace
public import BinaryAdjacencyRank.SupportedTerminalZeroEvent
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite physical incidence replacement: the spectral/moment row-bank
bounds and flat terminal class give the rare-event conclusion for every
nonempty nominal event. Both one/pair atom estimates and exceptional tails
are derived from the literal incidence pairings and independent packets. -/
theorem finite_terminal_incidence_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B ε δ M Z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hrowSmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hrowSmall₂ : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (hbudget₂ : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (P : Finset (sumZeroRowSpace (I := I) (E := R))) (hP : P.Nonempty) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  classical
  let bad := (D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S
  let W : (Fin m → Ω) → ℕ := fun ω => Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2) (π '' {w | F ω w ∈ bad}))
  let W₂ : (Fin m → Ω) → (Fin m → Ω) → ℕ := fun ω η => Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2) ((π.prodMap π) ''
      {ww : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F ω ww.1+F η ww.2 ∈ bad}))
  let rowBank := Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)
  have hrowBank : rowBank.Nonempty := ⟨x₀,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx₀⟩⟩
  let S' := S.image D.dualCoannihilator.dualRestrict
  let E₁ := fun ω => Submodule.span (ZMod 2) {ψ : Module.Dual (ZMod 2) R | ψ.comp (A ω) ∈ S'+S'}
  let E₂ := fun ω η => Submodule.span (ZMod 2)
    {ψ : Module.Dual (ZMod 2) (R × R) | ψ.comp ((A ω).prod (A η)) ∈ S'+S'}
  have hdim₁ (ω : Fin m → Ω) (hω : 0 < ν ω) : Module.finrank (ZMod 2) (E₁ ω) = W ω := by
    simpa only [E₁,S',W,bad] using incidence_physical_exceptional_dimension D π hπ e (F ω) (A ω) (hpairing ω hω) S
  have hdim₂ (ω η : Fin m → Ω) (hω : 0 < ν ω) (hη : 0 < ν η) :
      Module.finrank (ZMod 2) (E₂ ω η) = W₂ ω η := by
    let ep := (e.prodCongr e).trans (Module.dualProdDualEquivDual (ZMod 2) R R)
    have hπp : Function.Surjective (π.prodMap π) := by
      rintro ⟨q,q'⟩
      obtain ⟨w,hw⟩ := hπ q
      obtain ⟨w',hw'⟩ := hπ q'
      exact ⟨(w,w'),Prod.ext hw hw'⟩
    have hp (ww : (Fin m → ZMod 2) × (Fin m → ZMod 2)) (x : D.dualCoannihilator) :
        ep ((π.prodMap π) ww) (((A ω).prod (A η)) x) = ((F ω).coprod (F η)) ww x.val := by
      change e (π ww.1) (A ω x)+e (π ww.2) (A η x) = (F ω ww.1) x.val+(F η ww.2) x.val
      rw [hpairing ω hω,hpairing η hη]
    simpa only [E₂,S',W₂,bad,LinearMap.coprod_apply] using incidence_physical_exceptional_dimension D (π.prodMap π) hπp ep
      ((F ω).coprod (F η)) ((A ω).prod (A η)) hp S
  have hsingle (ω : Fin m → Ω) (hω : 0 < ν ω) (hW : W ω = 0)
      (y : sumZeroRowSpace (I := I) (E := R)) :
      (1-ε)/(Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ) ≤
        ((rowBank.filter (fun x => G x ω = y)).card : ℝ)/rowBank.card := by
    letI : Fintype (E₁ ω) := Fintype.ofFinite _
    have hh := conditioned_incidence_atom_bounds_of_rows rowLabel v x₀ hx₀ (A ω) (fun x => G x ω) (offset ω)
      (fun x hx i => hG ω hω x (by simpa only [Finset.mem_filter] using hx) i) (E₁ ω) S' (fun ψ hψ => Submodule.subset_span hψ) δ M Z ε
      hδ hδ₁ hM (by
        rw [hZdef]
        apply congrArg (fun B : Finset (∀ i, X i) => (Fintype.card D.dualCoannihilator : ℝ)*B.card/Fintype.card (∀ i, X i))
        ext x
        simp only [Finset.mem_filter]) hsmallfreq hmoment hrowSmall hbudget y
    have hlo := hh.2 ((hdim₁ ω hω).trans hW)
    apply le_of_le_of_eq hlo
    apply congrArg₂ (fun (B C : Finset (∀ i, X i)) => (B.card : ℝ)/C.card)
    · ext x
      simp only [rowBank,Finset.mem_filter,Finset.mem_univ,true_and]
    · ext x
      simp only [rowBank,Finset.mem_filter]
  have hpair (ω η : Fin m → Ω) (hω : 0 < ν ω) (hη : 0 < ν η)
      (y y' : sumZeroRowSpace (I := I) (E := R)) :
      ((rowBank.filter (fun x => G x ω = y ∧ G x η = y')).card : ℝ)/rowBank.card ≤
        (1+ε)*(2 : ℝ)^(W₂ ω η*(Fintype.card I-1))/
          (Fintype.card (sumZeroRowSpace (I := I) (E := R)) : ℝ)^2 := by
    letI : Fintype (E₂ ω η) := Fintype.ofFinite _
    have hh := conditioned_incidence_pair_atom_bound rowLabel v x₀ hx₀ (A ω) (A η)
      (fun x => G x ω) (fun x => G x η) (offset ω) (offset η) (fun x hx i => hG ω hω x (by simpa only [Finset.mem_filter] using hx) i)
      (fun x hx i => hG η hη x (by simpa only [Finset.mem_filter] using hx) i) (E₂ ω η) S'
      (fun ψ hψ => Submodule.subset_span hψ) δ M Z ε hδ hδ₁ hM (by
        rw [hZdef]
        apply congrArg (fun B : Finset (∀ i, X i) => (Fintype.card D.dualCoannihilator : ℝ)*B.card/Fintype.card (∀ i, X i))
        ext x
        simp only [Finset.mem_filter]) hsmallfreq hmoment hrowSmall₂ hbudget₂ y y'
    rw [hdim₂ ω η hω hη,mul_comm ((2 : ℝ)^_) (1+ε)] at hh
    apply le_of_eq_of_le ?_ hh
    apply congrArg₂ (fun (B C : Finset (∀ i, X i)) => (B.card : ℝ)/C.card)
    · ext x
      simp only [rowBank,Finset.mem_filter,Finset.mem_univ,true_and]
    · ext x
      simp only [rowBank,Finset.mem_filter]
  have hh := supported_terminal_physical_candidate_zero_event m (Fintype.card I) q₀ μ hμ hmass f
    u a b c z H B ε hε hε₁ hbound F hF C bad π T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut
    ν hνdef W (fun _ => rfl) W₂ (fun _ _ => rfl) rowBank hrowBank G (fun ω hω hw y => by
      apply le_of_le_of_eq (hsingle ω hω hw y)
      apply congrArg (fun B : Finset (∀ i, X i) => (B.card : ℝ)/rowBank.card)
      ext x
      simp only [Finset.mem_filter]) (fun ω η hω hη y y' => by
      apply le_of_eq_of_le ?_ (hpair ω η hω hη y y')
      apply congrArg (fun B : Finset (∀ i, X i) => (B.card : ℝ)/rowBank.card)
      ext x
      simp only [Finset.mem_filter]) P hP
  apply le_of_eq_of_le ?_ hh
  apply congrArg₂ (fun (B C : Finset (∀ i, X i)) => (B.card : ℝ)/C.card)
  · ext x
    simp only [rowBank,Finset.mem_filter,Finset.mem_univ,true_and]
  · ext x
    simp only [rowBank,Finset.mem_filter]
end BinaryAdjacencyRank
