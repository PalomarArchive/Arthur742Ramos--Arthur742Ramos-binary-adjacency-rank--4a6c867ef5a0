module
public import BinaryAdjacencyRank.ReserveComponentSelection
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Two actual reserve graphs combine over the same arbitrary base.
Every pair of local selections preserves its reserve degrees and adds its
base loads, with an explicit sum type for the combined candidates. -/
theorem exists_binary_reserve_selection_amalgamation {B A₁ A₂ C₁ C₂ : Type*}
    [Fintype B] [DecidableEq B] [Fintype A₁] [DecidableEq A₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype C₁] [DecidableEq C₁]
    [Fintype C₂] [DecidableEq C₂]
    (H : SimpleGraph B) (G₁ : SimpleGraph (B ⊕ A₁)) (G₂ : SimpleGraph (B ⊕ A₂))
    (hbase₁ : ∀ x y, ¬G₁.Adj (Sum.inl x) (Sum.inl y))
    (hbase₂ : ∀ x y, ¬G₂.Adj (Sum.inl x) (Sum.inl y)) :
    ∃ Γ : SimpleGraph (B ⊕ (A₁ ⊕ A₂)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ (f₁ : C₁ → A₁) (f₂ : C₂ → A₂), Function.Injective f₁ → Function.Injective f₂ →
        Function.Injective (Sum.map f₁ f₂) ∧
        (∀ c : C₁, (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inr (Sum.inl c)) =
          (G₁.comap (Sum.map id f₁)).degree (Sum.inr c)) ∧
        (∀ c : C₂, (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inr (Sum.inr c)) =
          (G₂.comap (Sum.map id f₂)).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+((G₁.comap (Sum.map id f₁)).degree (Sum.inl b) : ℤ)+
            ((G₂.comap (Sum.map id f₂)).degree (Sum.inl b) : ℤ) := by
  classical
  let Γ : SimpleGraph (B ⊕ (A₁ ⊕ A₂)) := {
    Adj := fun x y => match x,y with
      | .inl b,.inl b' => H.Adj b b'
      | .inl b,.inr (.inl a) => G₁.Adj (.inl b) (.inr a)
      | .inr (.inl a),.inl b => G₁.Adj (.inr a) (.inl b)
      | .inl b,.inr (.inr a) => G₂.Adj (.inl b) (.inr a)
      | .inr (.inr a),.inl b => G₂.Adj (.inr a) (.inl b)
      | .inr (.inl a),.inr (.inl a') => G₁.Adj (.inr a) (.inr a')
      | .inr (.inr a),.inr (.inr a') => G₂.Adj (.inr a) (.inr a')
      | _,_ => False
    symm := ⟨by
      rintro (b|(a|a)) (b'|(a'|a'))
      · exact H.adj_symm
      · exact G₁.adj_symm
      · exact G₂.adj_symm
      · exact G₁.adj_symm
      · exact G₁.adj_symm
      · exact id
      · exact G₂.adj_symm
      · exact id
      · exact G₂.adj_symm⟩
    loopless := ⟨by
      rintro (b|(a|a))
      · exact H.loopless.irrefl b
      · exact G₁.loopless.irrefl (Sum.inr a)
      · exact G₂.loopless.irrefl (Sum.inr a)⟩ }
  refine ⟨Γ,(fun _ _ => Iff.rfl),?_⟩
  intro f₁ f₂ hf₁ hf₂
  refine ⟨Sum.map_injective.mpr ⟨hf₁,hf₂⟩,?_,?_,?_⟩
  · intro c
    have h₁ := (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree_eq_sum_if_adj (R := ℕ) (Sum.inr (Sum.inl c))
    have h₂ := (G₁.comap (Sum.map id f₁)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
    simp only [Nat.cast_id] at h₁ h₂
    rw [h₁,h₂]
    simp only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,Γ,
      ite_false,Finset.sum_const_zero,add_zero,zero_add]
  · intro c
    have h₁ := (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree_eq_sum_if_adj (R := ℕ) (Sum.inr (Sum.inr c))
    have h₂ := (G₂.comap (Sum.map id f₂)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
    simp only [Nat.cast_id] at h₁ h₂
    rw [h₁,h₂]
    simp only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,Γ,
      ite_false,Finset.sum_const_zero,add_zero,zero_add]
  · intro b
    have hΓ := (Γ.comap (Sum.map id (Sum.map f₁ f₂))).degree_eq_sum_if_adj (R := ℤ) (Sum.inl b)
    have hH := H.degree_eq_sum_if_adj (R := ℤ) b
    have h₁ := (G₁.comap (Sum.map id f₁)).degree_eq_sum_if_adj (R := ℤ) (Sum.inl b)
    have h₂ := (G₂.comap (Sum.map id f₂)).degree_eq_sum_if_adj (R := ℤ) (Sum.inl b)
    rw [hΓ,hH,h₁,h₂]
    simp only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,Γ,
      hbase₁,hbase₂,ite_false,Finset.sum_const_zero,zero_add]
    ring
end BinaryAdjacencyRank
