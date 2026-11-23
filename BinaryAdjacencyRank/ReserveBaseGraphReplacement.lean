module
public import BinaryAdjacencyRank.IndependentReserveSelection
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A fixed reserve pattern can be combined with the main graph revealed
later. Every selected reserve degree is unchanged and the main degrees
are exactly the revealed main degree plus the prescribed reserve load. -/
theorem exists_reserve_base_graph_replacement {B A C : Type*}
    [Fintype B] [DecidableEq B] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hGbase : ∀ b b', ¬G.Adj (Sum.inl b) (Sum.inl b')) :
    ∃ K : SimpleGraph (B ⊕ A),
      (∀ x y, K.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ b a, K.Adj (Sum.inl b) (Sum.inr a) ↔ G.Adj (Sum.inl b) (Sum.inr a)) ∧
      (∀ a b, K.Adj (Sum.inr a) (Sum.inr b) ↔ G.Adj (Sum.inr a) (Sum.inr b)) ∧
      ∀ f : C → A,
        (∀ c, (K.comap (Sum.map id f)).degree (Sum.inr c) =
          (G.comap (Sum.map id f)).degree (Sum.inr c)) ∧
        ∀ b, (K.comap (Sum.map id f)).degree (Sum.inl b) =
          H.degree b+(G.comap (Sum.map id f)).degree (Sum.inl b) := by
  classical
  let K : SimpleGraph (B ⊕ A) := {
    Adj := fun x y => match x,y with
      | Sum.inl x,Sum.inl y => H.Adj x y
      | _,_ => G.Adj x y
    symm := ⟨by
      intro x y
      cases x <;> cases y
      · exact H.adj_symm
      · exact G.adj_symm
      · exact G.adj_symm
      · exact G.adj_symm⟩
    loopless := ⟨by intro x; cases x; exact H.loopless.irrefl _; exact G.loopless.irrefl _⟩ }
  have hbase (x y : B) : K.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y := Iff.rfl
  have hedge (b : B) (a : A) : K.Adj (Sum.inl b) (Sum.inr a) ↔ G.Adj (Sum.inl b) (Sum.inr a) := Iff.rfl
  have hback (a : A) (b : B) : K.Adj (Sum.inr a) (Sum.inl b) ↔ G.Adj (Sum.inr a) (Sum.inl b) := Iff.rfl
  have hres (a b : A) : K.Adj (Sum.inr a) (Sum.inr b) ↔ G.Adj (Sum.inr a) (Sum.inr b) := Iff.rfl
  refine ⟨K,hbase,hedge,hres,?_⟩
  intro f
  constructor
  · intro c
    have h₁ := (K.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
    have h₂ := (G.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
    simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,hback,hres] at h₁ h₂
    rw [h₁,h₂]
  · intro b
    have h₁ := (K.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inl b)
    have h₂ := (G.comap (Sum.map id f)).degree_eq_sum_if_adj (R := ℕ) (Sum.inl b)
    have hH := H.degree_eq_sum_if_adj (R := ℕ) b
    simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,
      hbase,hedge,hGbase,ite_false,Finset.sum_const_zero,zero_add] at h₁ h₂ hH
    rw [h₁,h₂,hH]
end BinaryAdjacencyRank
