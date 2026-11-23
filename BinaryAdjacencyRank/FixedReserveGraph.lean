module
public import BinaryAdjacencyRank.TransferGadget
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The fixed calibration vertices form an actual independent reserve,
see every controller, and have exactly their required ordinary neighbors. -/
theorem exists_fixed_reserve_graph {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p d : ℕ) (hd : Fintype.card I ≤ d)
    (R : Fin p → Finset O) (hR : ∀ a, (R a).card = d-Fintype.card I) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ Fin p),
      (∀ x y, ¬G.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ i a, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr a)) ∧
      (∀ o a, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr a) ↔ o ∈ R a) ∧
      ∀ a, G.degree (Sum.inr a) = d := by
  classical
  let G : SimpleGraph ((I ⊕ O) ⊕ Fin p) := {
    Adj := fun x y => match x,y with
      | Sum.inl (Sum.inl _),Sum.inr _ => True
      | Sum.inr _,Sum.inl (Sum.inl _) => True
      | Sum.inl (Sum.inr o),Sum.inr a => o ∈ R a
      | Sum.inr a,Sum.inl (Sum.inr o) => o ∈ R a
      | _,_ => False
    symm := ⟨by
      intro x y
      rcases x with (i|o)|a <;> rcases y with (j|o')|b <;> exact id⟩
    loopless := ⟨by
      intro x
      rcases x with (i|o)|a <;> simp⟩ }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (a : Fin p) : G.degree (Sum.inr a) = d := by
    have hh := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inr a)
    simp only [Nat.cast_id,Fintype.sum_sum_type] at hh
    have hI : (∑ i : I, if G.Adj (Sum.inr a) (Sum.inl (Sum.inl i)) then (1 : ℕ) else 0) = Fintype.card I := by simp [G]
    have hO : (∑ o : O, if G.Adj (Sum.inr a) (Sum.inl (Sum.inr o)) then (1 : ℕ) else 0) = (R a).card := by
      calc
        _ = ∑ o : O, if o ∈ R a then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro o _
          by_cases ho : o ∈ R a <;> simp only [G,ho,ite_true,ite_false]
        _ = _ := by simp
    have hA : (∑ b : Fin p, if G.Adj (Sum.inr a) (Sum.inr b) then (1 : ℕ) else 0) = 0 := by simp [G]
    rw [hI,hO,hA,hR] at hh
    omega
  exact ⟨G,(by rintro (i|o) (j|w) <;> exact not_false),(fun _ _ => not_false),(fun _ _ => trivial),
    (fun _ _ => Iff.rfl),hdeg⟩
end BinaryAdjacencyRank
