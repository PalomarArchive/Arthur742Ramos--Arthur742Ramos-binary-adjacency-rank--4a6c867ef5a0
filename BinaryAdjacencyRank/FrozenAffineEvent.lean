module
public import BinaryAdjacencyRank.FrozenWeightSlicing
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- The weight and frozen-table event is nonempty inside the genuine affine
matrix fibre of registered row equations and fixed column parities. -/
theorem frozen_weight_affine_event_nonempty {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (S : Finset C)
    (π : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ S} → ZMod 2))
    (hπ : ∀ w l, π w l = w l.val) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C) (hdeleted : (S.card : ℝ) ≤ (Fintype.card C : ℝ)/12)
    (hdistance : ∀ w ∈ K.map π, w ≠ 0 → w ≠ (fun _ => 1) →
      D+1 ≤ min (Finset.univ.filter (fun l => w l = 1)).card
        (Fintype.card {l : C // l ∉ S}-(Finset.univ.filter (fun l => w l = 1)).card))
    (hRD : 2*R < D+1) (hRn : 2*R < Fintype.card {l : C // l ∉ S})
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) (K.map π) *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card {l : C // l ∉ S})*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (w : I → ℕ) (z : J → ℕ)
    (hw : ∀ i, (Fintype.card C : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*Fintype.card C/3)
    (hz : ∀ j, (Fintype.card C : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*Fintype.card C/3)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (w i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (z j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    (Finset.univ.filter (fun M : {M : (I ⊕ J) → C → ZMod 2 //
      (∑ a, M a) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ a q, q ∈ K → (∑ l, q l*M a l) = ∑ l, q l*Sum.elim u v a l} =>
      (∀ i l, l ∈ S → M.val (Sum.inl i) l = u i l) ∧
      (∀ j l, l ∈ S → M.val (Sum.inr j) l = v j l) ∧
      (∀ i, (Finset.univ.filter (fun l => M.val (Sum.inl i) l = 1)).card = w i) ∧
      (∀ j, (Finset.univ.filter (fun l => M.val (Sum.inr j) l = 1)).card = z j) ∧
      ∀ l : {l : C // l ∉ S},
        |((∑ i, if M.val (Sum.inl i) l.val = 1 then (1 : ℝ) else 0)+
            (∑ j, if M.val (Sum.inr j) l.val = 1 then (1 : ℝ) else 0))-
          ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S})+
            (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S}))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) (K.map π)*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card {l : C // l ∉ S})*Real.exp (-Real.log (8/5 : ℝ)*D))))).Nonempty := by
  classical
  obtain ⟨x,y,hxf,hyf,hxw,hyw,hxt,hyt,hsum,hcols⟩ :=
    exists_frozen_coordinate_weight_slicing K hones S π hπ D R hn hdeleted hdistance hRD hRn hcode
      w z hw hz u v hu hv ε ε₁ ε₂ hε hεhalf hε₁ hε₂ hmix₁ hmix₂ hsmall
  let M : {M : (I ⊕ J) → C → ZMod 2 //
      (∑ a, M a) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ a q, q ∈ K → (∑ l, q l*M a l) = ∑ l, q l*Sum.elim u v a l} :=
    ⟨Sum.elim x y,by
      constructor
      · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hsum
      · intro a
        cases a with
        | inl i => exact hxt i
        | inr j => exact hyt j⟩
  exact ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxf,hyf,hxw,hyw,hcols⟩⟩
end BinaryAdjacencyRank
