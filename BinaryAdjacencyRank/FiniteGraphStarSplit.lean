module
public import BinaryAdjacencyRank.PhysicalControllerDegreeBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An exact role equivalence splitting all noncenter positions gives
the actual graph degree as the sum of its two exposed neighborhood blocks. -/
theorem finite_graph_degree_two_star_blocks {S I J : Type*}
    [Fintype S] [Fintype I] [Fintype J]
    (G : SimpleGraph S) (e : Unit ⊕ (I ⊕ J) ≃ S) (a : S) (ha : e (.inl ())=a) :
    (G.degree a:ℝ)=(∑ i, if G.Adj a (e (.inr (.inl i))) then (1:ℝ) else 0)+
      (∑ j, if G.Adj a (e (.inr (.inr j))) then (1:ℝ) else 0) := by
  classical
  calc
    _ = ∑ b, if G.Adj a b then (1:ℝ) else 0 := G.degree_eq_sum_if_adj a
    _ = ∑ b : Unit ⊕ (I ⊕ J), if G.Adj a (e b) then (1:ℝ) else 0 := (e.sum_comp _).symm
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_unique,ha]
      simp
end BinaryAdjacencyRank
