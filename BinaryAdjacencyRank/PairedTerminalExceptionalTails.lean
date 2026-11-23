module
public import BinaryAdjacencyRank.PairedPacketForms
public import BinaryAdjacencyRank.PairedClassReindex
public import BinaryAdjacencyRank.TerminalExceptionalMoment
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- Two terminal candidates have both required exceptional-dimension tails
under their actual product conditional law. The independent pivot tail
uses twice the packet length and exactly twice the class entropy. -/
theorem paired_terminal_exceptional_dimension_tails (m : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v,C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (W : (Fin m → Ω) → (Fin m → Ω) → ℕ)
    (hW : ∀ x y, W x y = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((π.prodMap π) ''
        {vw : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F x vw.1+F y vw.2 ∈ S}))) :
    (∑ x, ∑ y, if 0 < W x y then ν x*ν y else 0) ≤ Real.exp (-c*z) ∧
    ∀ q : ℕ, (∑ x, ∑ y, if q ≤ W x y then ν x*ν y else 0) ≤
      Real.exp (2*H-(b*z)*q) := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  have hw (ω : Fin m → Ω) : 0 ≤ w ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hTpos : 0 < ∑ ω ∈ T, w ω := (Real.exp_pos _).trans_le hT
  obtain ⟨hν,hνmass⟩ : (∀ x, 0 ≤ ν x) ∧ (∑ x, ν x = 1) := by
    simpa only [hνdef] using terminal_candidate_law w hw T hTpos
  let νpair : ((Fin m → Ω) × (Fin m → Ω)) → ℝ := fun xy => ν xy.1*ν xy.2
  let L : ((Fin m → Ω) × (Fin m → Ω)) →
      ((Fin m → ZMod 2) × (Fin m → ZMod 2)) →ₗ[ZMod 2] E :=
    fun xy => (F xy.1).coprod (F xy.2)
  let πpair := π.prodMap π
  have hN : (Fintype.card ((Fin m → ZMod 2) × (Fin m → ZMod 2)) : ℝ) ≤
      Real.exp (((m+m : ℕ) : ℝ)*Real.log 2) := by
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [pow_add]
  have hanti (vw : (Fin m → ZMod 2) × (Fin m → ZMod 2))
      (hv : πpair vw ≠ 0) (e₀ : E) :
      (∑ xy, if L xy vw = e₀ then νpair xy else 0) ≤ 2*Real.exp (-a*z) := by
    have hv' : π vw.1 ≠ 0 ∨ π vw.2 ≠ 0 := by
      by_contra hh
      push Not at hh
      apply hv
      change (π vw.1,π vw.2) = 0
      exact Prod.ext hh.1 hh.2
    simpa only [hνdef,νpair,L,LinearMap.coprod_apply] using
      paired_terminal_linear_atom_bound w w hw hw T T hTpos hTpos
        (fun x v => F x v) (fun x v => F x v) C C {v | π v = 0} {v | π v = 0}
        (Real.exp (-a*z)) hflat hflat vw.1 vw.2 hv' e₀
  constructor
  · have hh := exceptional_positive_dimension_exponential_bound νpair
      (fun xy => mul_nonneg (hν _) (hν _)) L πpair S
      (((m+m : ℕ) : ℝ)*Real.log 2) B a c z hanti hN hS hsmall
    simpa only [Fintype.sum_prod_type,νpair,L,πpair,LinearMap.coprod_apply,← hW] using hh
  · intro q
    obtain ⟨e,hl,hr⟩ := exists_paired_packet_equiv m Ω
    obtain ⟨ec,hcl,hcr⟩ := exists_paired_coefficient_equiv m
    obtain ⟨F₂,π₂,hF₂,hFpair,hπpair⟩ := exists_doubled_packet_maps m f F hF π e hl hr ec hcl hcr
    let μ₂ : Fin (m+m) → Ω → ℝ := Fin.addCases μ μ
    let f₂ : Fin (m+m) → Ω → E := Fin.addCases f f
    let T₂ := (T.product T).image e
    let w₂ : (Fin (m+m) → Ω) → ℝ := fun ω => ∏ j, μ₂ j (ω j)
    have hw₂ (x y : Fin m → Ω) : w₂ (e (x,y)) = w x*w y := by
      dsimp only [w₂,w,μ₂]
      rw [paired_packet_product_weight m e hl hr]
      simp only [Fin.addCases_left,Fin.addCases_right]
    obtain ⟨hμ₂,hmass₂,hbound₂⟩ := doubled_packet_coordinate_laws m μ f (Real.exp (-u*z)) hμ hmass hbound
    have hT₂ : Real.exp (-(2*H)) ≤ ∑ ω ∈ T₂, w₂ ω :=
      by
      simpa only [neg_mul] using reindexed_pair_class_exponential_mass e T w w₂ hw₂ H hT
    have hh := conditional_exceptional_span_tail (m+m) q μ₂ hμ₂ hmass₂ f₂ B u b z (2*H)
      hbound₂ F₂ hF₂ S π₂ hS hlarge T₂ hT₂
    have hid (x y : Fin m → Ω) : Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π₂ '' {v | F₂ (e (x,y)) v ∈ S})) = W x y := by
      rw [hW]
      apply congrArg (fun D : Submodule (ZMod 2) (Q × Q) => Module.finrank (ZMod 2) D)
      exact paired_exceptional_span_reindex ec π π₂ (F x) (F y) (F₂ (e (x,y))) hπpair (hFpair x y) (S : Set E)
    have hlaw (x y : Fin m → Ω) :
        (if e (x,y) ∈ T₂ then w₂ (e (x,y))/(∑ z ∈ T₂, w₂ z) else 0) = ν x*ν y := by
      rw [hνdef,hνdef]
      exact reindexed_pair_class_law e T w w₂ hw₂ x y
    have hevent : (∑ ω : Fin (m+m) → Ω,
        if q ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (π₂ '' {v | F₂ ω v ∈ S})) then
          (if ω ∈ T₂ then w₂ ω/(∑ z ∈ T₂, w₂ z) else 0) else 0) =
        ∑ x, ∑ y, if q ≤ W x y then ν x*ν y else 0 := by
      rw [← e.sum_comp,Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [hid,hlaw]
    rw [← hevent,terminal_candidate_event]
    exact hh
end BinaryAdjacencyRank
