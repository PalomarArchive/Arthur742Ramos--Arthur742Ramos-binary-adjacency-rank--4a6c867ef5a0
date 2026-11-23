module
public import BinaryAdjacencyRank.SelectedReserveDegrees
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An injective reserve selection preserves selected degrees whenever
it contains every reserve neighbor of every selected vertex. -/
theorem complete_reserve_selection_degree {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (f : C → A) (hf : Function.Injective f)
    (hcomplete : ∀ c a, G.Adj (Sum.inr (f c)) (Sum.inr a) → ∃ c', f c' = a) (c : C) :
    (G.comap (Sum.map id f)).degree (Sum.inr c) = G.degree (Sum.inr (f c)) := by
  classical
  have hsum : (∑ d : C, if G.Adj (Sum.inr (f c)) (Sum.inr (f d)) then (1 : ℕ) else 0) =
      ∑ a : A, if G.Adj (Sum.inr (f c)) (Sum.inr a) then (1 : ℕ) else 0 := by
    calc
      _ = ∑ a ∈ Finset.univ.image f, if G.Adj (Sum.inr (f c)) (Sum.inr a) then (1 : ℕ) else 0 :=
        (Finset.sum_image (fun _ _ _ _ h => hf h)).symm
      _ = _ := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro a _ ha
        apply if_neg
        intro hadj
        obtain ⟨d,hd⟩ := hcomplete c a hadj
        exact ha (Finset.mem_image.mpr ⟨d,Finset.mem_univ _,hd⟩)
  have h₁ := (G.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
  have h₂ := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inr (f c))
  simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq] at h₁ h₂
  rw [h₁,h₂,hsum]

/-- Choosing either complete alternative block retains all selected
panel degrees when no reserve edge joins the two alternatives. -/
theorem two_alternative_block_selection_degree {B A : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A]
    (G : SimpleGraph (B ⊕ (Bool × A)))
    (hcross : ∀ a b, ¬G.Adj (Sum.inr (false,a)) (Sum.inr (true,b))) (b : Bool) (a : A) :
    (G.comap (Sum.map id (fun c : A => (b,c)))).degree (Sum.inr a) = G.degree (Sum.inr (b,a)) := by
  apply complete_reserve_selection_degree G (fun c => (b,c))
    (fun x y h => congrArg Prod.snd h)
  intro c d hadj
  rcases d with ⟨b',d⟩
  cases b <;> cases b'
  · exact ⟨d,rfl⟩
  · exact (hcross c d hadj).elim
  · exact (hcross d c (G.adj_symm hadj)).elim
  · exact ⟨d,rfl⟩
end BinaryAdjacencyRank
