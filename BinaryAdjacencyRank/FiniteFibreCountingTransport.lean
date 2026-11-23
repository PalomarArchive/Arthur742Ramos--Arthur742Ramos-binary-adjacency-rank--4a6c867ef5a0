module
public import BinaryAdjacencyRank.ClassRowFailureIntegration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Exact event counts on a finite trace fibre after an arbitrary
physical-vertex-preserving equivalence to its product of refined cells. -/
theorem finite_fibre_equiv_event_card {X Z : Type*} [Fintype X] [Fintype Z]
    (P Q : X → Prop) [DecidablePred P] [DecidablePred Q] (e : {x : X // P x} ≃ Z) :
    (Finset.univ.filter (fun x => P x ∧ Q x)).card=
      (Finset.univ.filter (fun z : Z => Q (e.symm z).val)).card := by
  classical
  apply Finset.card_bij (fun x hx => e ⟨x,by
    have hh := hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hh
    exact hh.1⟩)
  · intro x hx
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx ⊢
    simpa only [e.symm_apply_apply] using hx.2
  · intro x hx y hy h
    exact congrArg Subtype.val (e.injective h)
  · intro z hz
    refine ⟨(e.symm z).val,?_,?_⟩
    · simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
      exact ⟨(e.symm z).property,hz⟩
    · exact e.apply_symm_apply z

/-- A conditional bad-row estimate on the refined product transports
back to the actual trace fibre. The bad event need only be included in the
refined bad event, as for a failure witnessed by one reference packet. -/
theorem finite_fibre_equiv_failure_bound {X Z : Type*} [Fintype X] [Fintype Z]
    (P valid bad : X → Prop) [DecidablePred P] [DecidablePred valid] [DecidablePred bad] (e : {x : X // P x} ≃ Z)
    (validZ badZ : Z → Prop) [DecidablePred validZ] [DecidablePred badZ] (ε : ℝ)
    (hvalid : ∀ x : {x : X // P x}, valid x.val ↔ validZ (e x))
    (hbad : ∀ x : {x : X // P x}, valid x.val → bad x.val → badZ (e x))
    (hrows : ((Finset.univ.filter (fun z => validZ z ∧ badZ z)).card:ℝ) ≤
      ε*((Finset.univ.filter validZ).card:ℝ)) :
    ((Finset.univ.filter (fun x => P x ∧ valid x ∧ bad x)).card:ℝ) ≤
      ε*((Finset.univ.filter (fun x => P x ∧ valid x)).card:ℝ) := by
  classical
  rw [finite_fibre_equiv_event_card P (fun x => valid x ∧ bad x) e,
    finite_fibre_equiv_event_card P valid e]
  have hgood : Finset.univ.filter (fun z : Z => valid (e.symm z).val)=Finset.univ.filter validZ := by
    ext z
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    simpa only [e.apply_symm_apply] using hvalid (e.symm z)
  rw [hgood]
  apply le_trans ?_ hrows
  apply (Nat.cast_le (α := ℝ)).mpr
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
  have hv := (hvalid (e.symm z)).mp hz.1
  have hb := hbad (e.symm z) hz.1 hz.2
  simpa only [e.apply_symm_apply] using And.intro hv hb
end BinaryAdjacencyRank
