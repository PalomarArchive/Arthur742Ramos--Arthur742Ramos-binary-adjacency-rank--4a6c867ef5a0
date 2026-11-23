module
public import BinaryAdjacencyRank.FixedReserveGraph
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual fixed reserve graph has its literal ordinary loads and
exactly p extra neighbors at every controller, ready for amalgamation. -/
theorem exists_fixed_reserve_graph_with_loads {I O : Type*} [Fintype I] [DecidableEq I]
    [Fintype O] [DecidableEq O] (p d : ℕ) (hd : Fintype.card I ≤ d)
    (R : Fin p → Finset O) (hR : ∀ a, (R a).card = d-Fintype.card I) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ Fin p),
      (∀ x y, ¬G.Adj (Sum.inl x) (Sum.inl y)) ∧
      (∀ a b, ¬G.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ i a, G.Adj (Sum.inl (Sum.inl i)) (Sum.inr a)) ∧
      (∀ o a, G.Adj (Sum.inl (Sum.inr o)) (Sum.inr a) ↔ o ∈ R a) ∧
      (∀ a, G.degree (Sum.inr a) = d) ∧
      (∀ i, G.degree (Sum.inl (Sum.inl i)) = p) ∧
      ∀ o, G.degree (Sum.inl (Sum.inr o)) = ∑ a : Fin p, if o ∈ R a then 1 else 0 := by
  classical
  obtain ⟨G,hbase,hind,hctrl,hord,hdegree⟩ := exists_fixed_reserve_graph p d hd R hR
  refine ⟨G,hbase,hind,hctrl,hord,hdegree,?_,?_⟩
  · intro i
    have hh := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inl (Sum.inl i))
    simpa only [Nat.cast_id,Fintype.sum_sum_type,hbase,ite_false,Finset.sum_const_zero,zero_add,
      hctrl,ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using hh
  · intro o
    have hh := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inl (Sum.inr o))
    simpa only [Nat.cast_id,Fintype.sum_sum_type,hbase,ite_false,Finset.sum_const_zero,zero_add,hord] using hh
end BinaryAdjacencyRank
