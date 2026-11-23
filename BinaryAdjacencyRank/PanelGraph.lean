module
public import BinaryAdjacencyRank.TransferGadget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The two alternatives of a panel are actual graphs: a low complete
bipartite graph with no controller edges, and a high independent set with
prescribed controller edges. Ordinary incidences agree, and all reserve
vertices have the same target degree. -/
theorem exists_panel_graph {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p q d : ℕ) (hp : p ≤ d) (hq : q ≤ d)
    (C : Fin p ⊕ Fin q → Finset I)
    (hCp : ∀ i : Fin p, (C (Sum.inl i)).card = q)
    (hCq : ∀ i : Fin q, (C (Sum.inr i)).card = p)
    (R : Fin p ⊕ Fin q → Finset O)
    (hRp : ∀ i : Fin p, (R (Sum.inl i)).card = d - q)
    (hRq : ∀ i : Fin q, (R (Sum.inr i)).card = d - p) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ (Bool × (Fin p ⊕ Fin q))),
      (∀ b s, G.degree (Sum.inr (b, s)) = d) ∧
      (∀ i : I, ∀ s, ¬G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (false, s))) ∧
      (∀ i : I, ∀ s, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (true, s)) ↔ i ∈ C s) ∧
      (∀ o : O, ∀ b s, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr (b, s)) ↔ o ∈ R s) ∧
      (∀ s u, ¬G.Adj (Sum.inr (true, s)) (Sum.inr (true, u))) ∧
      (∀ s u, ¬G.Adj (Sum.inr (false, s)) (Sum.inr (true, u))) ∧
      (∀ i : Fin p, ∀ j : Fin q, G.Adj (Sum.inr (false, Sum.inl i)) (Sum.inr (false, Sum.inr j))) ∧
      (∀ i j : Fin p, ¬G.Adj (Sum.inr (false, Sum.inl i)) (Sum.inr (false, Sum.inl j))) ∧
      (∀ i j : Fin q, ¬G.Adj (Sum.inr (false, Sum.inr i)) (Sum.inr (false, Sum.inr j))) := by
  classical
  let B : (Fin p ⊕ Fin q) → (Fin p ⊕ Fin q) → Prop := fun s u => match s, u with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  let G : SimpleGraph ((I ⊕ O) ⊕ (Bool × (Fin p ⊕ Fin q))) := {
    Adj := fun x y => match x, y with
      | Sum.inl (Sum.inl i), Sum.inr (b, s) => b = true ∧ i ∈ C s
      | Sum.inr (b, s), Sum.inl (Sum.inl i) => b = true ∧ i ∈ C s
      | Sum.inl (Sum.inr o), Sum.inr (_, s) => o ∈ R s
      | Sum.inr (_, s), Sum.inl (Sum.inr o) => o ∈ R s
      | Sum.inr (b, s), Sum.inr (c, u) => b = false ∧ c = false ∧ B s u
      | _, _ => False
    symm := ⟨by
      intro x y
      rcases x with (i | o) | ⟨b, s⟩ <;> rcases y with (j | w) | ⟨c, u⟩
      all_goals try exact id
      rcases s with i | j <;> rcases u with w | z <;> simp [B, and_comm]
      ⟩
    loopless := ⟨by
      intro x
      rcases x with (i | o) | ⟨b, s⟩
      · simp
      · simp
      · rcases s with i | j <;> simp [B]⟩ }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hO (b : Bool) (s : Fin p ⊕ Fin q) :
      (∑ o : O, if G.Adj (Sum.inr (b, s)) (Sum.inl (Sum.inr o)) then (1 : ℤ) else 0) = (R s).card := by
    calc
      _ = ∑ o : O, if o ∈ R s then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro o _
        simp only [G]
        split_ifs <;> rfl
      _ = (R s).card := by simp
  have hI (b : Bool) (s : Fin p ⊕ Fin q) :
      (∑ i : I, if G.Adj (Sum.inr (b, s)) (Sum.inl (Sum.inl i)) then (1 : ℤ) else 0) =
        if b then (C s).card else 0 := by
    cases b
    · simp [G]
    · calc
        _ = ∑ i : I, if i ∈ C s then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [G, and_self_left, true_and]
        _ = (C s).card := by simp
  have hV (b : Bool) (s : Fin p ⊕ Fin q) :
      (∑ u : Bool × (Fin p ⊕ Fin q), if G.Adj (Sum.inr (b, s)) (Sum.inr u) then (1 : ℤ) else 0) =
        if b then 0 else (Sum.elim (fun _ : Fin p => q) (fun _ : Fin q => p) s : ℤ) := by
    simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_bool]
    rcases s with i | j <;> cases b <;> simp [G, B]
  have hdeg (b : Bool) (s : Fin p ⊕ Fin q) : G.degree (Sum.inr (b, s)) = d := by
    have hh := G.degree_eq_sum_if_adj (R := ℤ) (Sum.inr (b, s))
    simp only [Fintype.sum_sum_type] at hh
    rw [hI, hO, hV] at hh
    rcases s with i | j <;> cases b
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, hCp, hCq, hRp, hRq, Sum.elim_inl, Sum.elim_inr] at hh
    all_goals omega
  refine ⟨G, hdeg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [G, B]
end BinaryAdjacencyRank
