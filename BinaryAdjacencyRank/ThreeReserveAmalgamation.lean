module
public import BinaryAdjacencyRank.BinaryReserveAmalgamation
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Transfer, panel and fixed components share one base graph, with
explicit physical candidate sum types and all selections quantified after
the combined graph is fixed. -/
theorem exists_three_reserve_selection_amalgamation {B A₁ A₂ A₃ C₁ C₂ C₃ : Type*}
    [Fintype B] [DecidableEq B] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype A₃] [DecidableEq A₃]
    [Fintype C₁] [DecidableEq C₁] [Fintype C₂] [DecidableEq C₂] [Fintype C₃] [DecidableEq C₃]
    (H : SimpleGraph B) (G₁ : SimpleGraph (B ⊕ A₁)) (G₂ : SimpleGraph (B ⊕ A₂))
    (G₃ : SimpleGraph (B ⊕ A₃))
    (hbase₁ : ∀ x y, ¬G₁.Adj (Sum.inl x) (Sum.inl y))
    (hbase₂ : ∀ x y, ¬G₂.Adj (Sum.inl x) (Sum.inl y))
    (hbase₃ : ∀ x y, ¬G₃.Adj (Sum.inl x) (Sum.inl y)) :
    ∃ Γ : SimpleGraph (B ⊕ ((A₁ ⊕ A₂) ⊕ A₃)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ (f₁ : C₁ → A₁) (f₂ : C₂ → A₂) (f₃ : C₃ → A₃),
        Function.Injective f₁ → Function.Injective f₂ → Function.Injective f₃ →
        Function.Injective (Sum.map (Sum.map f₁ f₂) f₃) ∧
        (∀ c : C₁, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inl (Sum.inl c))) =
          (G₁.comap (Sum.map id f₁)).degree (Sum.inr c)) ∧
        (∀ c : C₂, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inl (Sum.inr c))) =
          (G₂.comap (Sum.map id f₂)).degree (Sum.inr c)) ∧
        (∀ c : C₃, (Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inr (Sum.inr c)) =
          (G₃.comap (Sum.map id f₃)).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sum.map (Sum.map f₁ f₂) f₃))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+((G₁.comap (Sum.map id f₁)).degree (Sum.inl b) : ℤ)+
            ((G₂.comap (Sum.map id f₂)).degree (Sum.inl b) : ℤ)+
              ((G₃.comap (Sum.map id f₃)).degree (Sum.inl b) : ℤ) := by
  classical
  letI : DecidableRel (⊥ : SimpleGraph B).Adj := fun _ _ => Classical.propDecidable _
  obtain ⟨Γ₁₂,hbase₁₂,hsel₁₂⟩ := exists_binary_reserve_selection_amalgamation (C₁ := C₁) (C₂ := C₂)
    (⊥ : SimpleGraph B) G₁ G₂ hbase₁ hbase₂
  have hbase₁₂' : ∀ x y, ¬Γ₁₂.Adj (Sum.inl x) (Sum.inl y) := by
    intro x y h
    exact (hbase₁₂ x y).mp h
  obtain ⟨Γ,hbase,hsel⟩ := exists_binary_reserve_selection_amalgamation (C₁ := C₁ ⊕ C₂) (C₂ := C₃)
    H Γ₁₂ G₃ hbase₁₂' hbase₃
  refine ⟨Γ,hbase,?_⟩
  intro f₁ f₂ f₃ hf₁ hf₂ hf₃
  have h₁₂ := hsel₁₂ f₁ f₂ hf₁ hf₂
  have hall := hsel (Sum.map f₁ f₂) f₃ h₁₂.1 hf₃
  refine ⟨hall.1,(fun c => (hall.2.1 (Sum.inl c)).trans (h₁₂.2.1 c)),
    (fun c => (hall.2.1 (Sum.inr c)).trans (h₁₂.2.2.1 c)),hall.2.2.1,?_⟩
  intro b
  have hlocal := h₁₂.2.2.2 b
  have hglobal := hall.2.2.2 b
  have hbot : ((⊥ : SimpleGraph B).degree b : ℤ) = 0 := by
    rw [(⊥ : SimpleGraph B).degree_eq_sum_if_adj (R := ℤ)]
    simp
  rw [hbot,zero_add] at hlocal
  rw [hlocal] at hglobal
  linarith only [hglobal]
end BinaryAdjacencyRank
