module
public import BinaryAdjacencyRank.TransferGadget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Any finite family of actual reserve gadgets can share its controller
and ordinary base, with disjoint reserve copies and unchanged reserve degrees. -/
theorem exists_reserve_graph_amalgamation {K B : Type*} [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B] {A : K → Type*} [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    (H : SimpleGraph B) (G : ∀ k, SimpleGraph (B ⊕ A k)) :
    ∃ Γ : SimpleGraph (B ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ k x a, Γ.Adj (Sum.inl x) (Sum.inr ⟨k,a⟩) ↔ (G k).Adj (Sum.inl x) (Sum.inr a)) ∧
      (∀ k a b, Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨k,b⟩) ↔ (G k).Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ k l, k ≠ l → ∀ a b, ¬Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨l,b⟩)) ∧
      ∀ k a, Γ.degree (Sum.inr ⟨k,a⟩) = (G k).degree (Sum.inr a) := by
  classical
  let Γ : SimpleGraph (B ⊕ (Σ k, A k)) := {
    Adj := fun x y => match x,y with
      | Sum.inl x,Sum.inl y => H.Adj x y
      | Sum.inl x,Sum.inr ⟨k,a⟩ => (G k).Adj (Sum.inl x) (Sum.inr a)
      | Sum.inr ⟨k,a⟩,Sum.inl y => (G k).Adj (Sum.inr a) (Sum.inl y)
      | Sum.inr ⟨k,a⟩,Sum.inr ⟨l,b⟩ => ∃ h : k = l, (G k).Adj (Sum.inr a) (Sum.inr (h.symm ▸ b))
    symm := ⟨by
      intro x y
      rcases x with x | ⟨k,a⟩ <;> rcases y with y | ⟨l,b⟩
      · exact H.adj_symm
      · exact (G l).adj_symm
      · exact (G k).adj_symm
      · rintro ⟨h,hh⟩
        cases h
        exact ⟨rfl,(G k).adj_symm hh⟩⟩
    loopless := ⟨by
      intro x
      rcases x with x | ⟨k,a⟩
      · exact H.loopless.irrefl x
      · rintro ⟨h,hh⟩
        exact (G k).loopless.irrefl (Sum.inr a) hh⟩ }
  letI : DecidableRel Γ.Adj := fun _ _ => Classical.propDecidable _
  have hs (k : K) (a b : A k) :
      Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨k,b⟩) ↔ (G k).Adj (Sum.inr a) (Sum.inr b) := by
    constructor
    · rintro ⟨h,hh⟩
      exact hh
    · intro hh
      exact ⟨rfl,hh⟩
  have hc (k l : K) (h : k ≠ l) (a : A k) (b : A l) :
      ¬Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr ⟨l,b⟩) := by
    rintro ⟨hh,_⟩
    exact h hh
  have hdeg (k : K) (a : A k) : Γ.degree (Sum.inr ⟨k,a⟩) = (G k).degree (Sum.inr a) := by
    have hsum : (∑ p : (Σ l, A l), if Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inr p) then (1 : ℕ) else 0) =
        ∑ b : A k, if (G k).Adj (Sum.inr a) (Sum.inr b) then (1 : ℕ) else 0 := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single k]
      · apply Finset.sum_congr rfl
        intro b _
        simp only [hs]
      · intro l _ hl
        apply Finset.sum_eq_zero
        intro b _
        exact if_neg (hc k l (Ne.symm hl) a b)
      · intro hh
        exact (hh (Finset.mem_univ k)).elim
    have hdΓ := Γ.degree_eq_sum_if_adj (R := ℕ) (Sum.inr ⟨k,a⟩)
    have hdG := (G k).degree_eq_sum_if_adj (R := ℕ) (Sum.inr a)
    simp only [Nat.cast_id] at hdΓ hdG
    rw [hdΓ,hdG,Fintype.sum_sum_type,Fintype.sum_sum_type,hsum]
  exact ⟨Γ,(fun _ _ => Iff.rfl),(fun _ _ _ => Iff.rfl),hs,hc,hdeg⟩
end BinaryAdjacencyRank
