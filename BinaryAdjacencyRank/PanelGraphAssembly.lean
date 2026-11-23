module
public import BinaryAdjacencyRank.ReserveAmalgamation
public import BinaryAdjacencyRank.CompleteReserveSelection
public import BinaryAdjacencyRank.IndependentReserveSelection
public import BinaryAdjacencyRank.PanelGraph
public import BinaryAdjacencyRank.PanelTotalCorrection
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- All paired panels form one fixed actual graph. Every ternary panel
switch has its stated controller load change, with distinct selected vertices,
fixed ordinary loads, fixed reserve degrees and the exact selected size. -/
theorem exists_paired_panel_graph_assembly {J I O : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (p q : J → ℕ) (d : ℕ) (hp : ∀ j, p j ≤ d) (hq : ∀ j, q j ≤ d)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset I)
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (R : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset O)
    (hRp : ∀ u a, (R u (Sum.inl a)).card = d-q u.1)
    (hRq : ∀ u a, (R u (Sum.inr a)).card = d-p u.1)
    (ℓ : J → I → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : (Fin (p j) ⊕ Fin (q j)), if i ∈ C j a then (1 : ℤ) else 0)
    (H : SimpleGraph (I ⊕ O)) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = d) ∧
      Fintype.card (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) = ∑ j, 2*(p j+q j) ∧
      ∀ δ : J → ℤ, (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) →
      ∃ s : J → Bool → Bool,
        Function.Injective (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
          (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))) ∧
        (∀ u a,
          (Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inr ⟨u,a⟩) = d) ∧
        (∀ o : O,
          ((Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inl (Sum.inr o)) : ℤ) = (H.degree (Sum.inr o) : ℤ)+
                ∑ u : J × Bool, ∑ a : (Fin (p u.1) ⊕ Fin (q u.1)), if o ∈ R u a then (1 : ℤ) else 0) ∧
        ∀ i : I,
          ((Γ.comap (Sum.map id (fun a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) =>
            (⟨a.1,(s a.1.1 a.1.2,a.2)⟩ : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - (∑ j, ℓ j i) = ∑ j, δ j*ℓ j i := by
  classical
  choose G hdegree hlo hhi hord hind hcross hlow hlowp hlowq using fun u : J × Bool =>
    exists_panel_graph (p u.1) (q u.1) d (hp u.1) (hq u.1) (C u.1) (hCp u.1) (hCq u.1) (R u) (hRp u) (hRq u)
  obtain ⟨Γ,hΓbase,hΓedge,hΓsame,hΓcross,hΓdeg⟩ := exists_reserve_graph_amalgamation H G
  have hdeg (u : J × Bool) (b : Bool) (a : Fin (p u.1) ⊕ Fin (q u.1)) :
      Γ.degree (Sum.inr ⟨u,(b,a)⟩) = d := (hΓdeg u (b,a)).trans (hdegree u b a)
  have hdiff (u : J × Bool) (b c : Bool) (hbc : b ≠ c) (a a' : Fin (p u.1) ⊕ Fin (q u.1)) :
      ¬Γ.Adj (Sum.inr ⟨u,(b,a)⟩) (Sum.inr ⟨u,(c,a')⟩) := by
    rw [hΓsame]
    cases b <;> cases c
    · exact (hbc rfl).elim
    · exact hcross u a a'
    · exact fun hh => hcross u a' a ((G u).adj_symm hh)
    · exact (hbc rfl).elim
  refine ⟨Γ,hΓbase,hdeg,?_,?_⟩
  · simp only [Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Fintype.sum_prod_type,Fintype.sum_bool]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · intro δ hδ
    choose s hs using fun j => exists_panel_pair_switch (ℓ j) (δ j) (hδ j)
    let f : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))) →
        (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))) := fun a => ⟨a.1,(s a.1.1 a.1.2,a.2)⟩
    have hf : Function.Injective f := by
      intro a b hab
      exact congrArg (fun a : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))) => (⟨a.1,a.2.2⟩ : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))))) hab
    have hcomplete (a : (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))))
        (b : (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))))
        (hab : Γ.Adj (Sum.inr (f a)) (Sum.inr b)) : ∃ a', f a' = b := by
      rcases a with ⟨u,a⟩
      rcases b with ⟨w,b,d'⟩
      have huw : u = w := by
        by_contra hh
        exact hΓcross u w hh _ _ hab
      subst w
      have hbs : b = s u.1 u.2 := by
        by_contra hh
        exact hdiff u (s u.1 u.2) b (Ne.symm hh) a d' hab
      subst b
      exact ⟨⟨u,d'⟩,rfl⟩
    have hctrl (u : J × Bool) (b : Bool) (i : I) :
        (∑ a : (Fin (p u.1) ⊕ Fin (q u.1)),
          if (G u).Adj (Sum.inl (Sum.inl i)) (Sum.inr (b,a)) then (1 : ℤ) else 0) =
        if b then ℓ u.1 i else 0 := by
      cases b
      · simp only [hlo,ite_false,Finset.sum_const_zero,Bool.false_eq_true,↓reduceIte]
      · simp only [hhi,↓reduceIte]
        exact (hℓ u.1 i).symm
    refine ⟨s,hf,?_,?_,?_⟩
    · intro u a
      exact (complete_reserve_selection_degree Γ f hf hcomplete ⟨u,a⟩).trans (hdeg u (s u.1 u.2) a)
    · intro o
      have hh := reserve_selection_base_degree_sum Γ H hΓbase f (Sum.inr o)
      simpa only [f,Fintype.sum_sigma,hΓedge,hord] using hh
    · intro i
      have hh := reserve_selection_base_degree_sum Γ H hΓbase f (Sum.inl i)
      simp only [f,Fintype.sum_sigma,hΓedge,hctrl,Fintype.sum_prod_type] at hh
      have hload : (∑ j : J, ∑ b : Bool, if s j b then ℓ j i else 0)-(∑ j : J, ℓ j i) =
          ∑ j : J, δ j*ℓ j i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun j _ => hs j i)
      rw [hh]
      linarith only [hload]
end BinaryAdjacencyRank
