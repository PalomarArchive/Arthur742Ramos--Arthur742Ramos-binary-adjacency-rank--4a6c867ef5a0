module
public import BinaryAdjacencyRank.SelectedReserveDegrees
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- With independent reserve alternatives, every physical selection keeps
all selected reserve degrees, since every neighbor lies in the common base. -/
theorem independent_reserve_selection_degree {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (hind : ∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b))
    (f : C → A) (c : C) :
    (G.comap (Sum.map id f)).degree (Sum.inr c) = G.degree (Sum.inr (f c)) := by
  classical
  have h₁ := (G.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
  have h₂ := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inr (f c))
  simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,
    hind,ite_false,Finset.sum_const_zero,add_zero] at h₁ h₂
  rw [h₁,h₂]

/-- The selected base degree has its exact integer decomposition into the
fixed base graph and all selected reserve incidences. -/
theorem reserve_selection_base_degree_sum {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hbase : ∀ x y, G.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y)
    (f : C → A) (b : B) :
    ((G.comap (Sum.map id f)).degree (Sum.inl b) : ℤ) =
      (H.degree b : ℤ)+∑ c : C, if G.Adj (Sum.inl b) (Sum.inr (f c)) then (1 : ℤ) else 0 := by
  classical
  have h₁ := (G.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℤ) (Sum.inl b)
  have h₂ := H.degree_eq_sum_if_adj (R := ℤ) b
  simp only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,hbase] at h₁
  rw [h₁,h₂]
end BinaryAdjacencyRank
