module
public import BinaryAdjacencyRank.TransferGadget
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Restricting to an allowed reserve choice preserves every selected
reserve degree whenever that choice contains all of its reserve neighbors. -/
theorem selected_closed_reserve_degree {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (G : SimpleGraph (B ⊕ A)) (S : Finset A)
    (hclosed : ∀ a ∈ S, ∀ b, G.Adj (Sum.inr a) (Sum.inr b) → b ∈ S) (a : S) :
    (G.comap (Sum.map id (fun x : S => x.val))).degree (Sum.inr a) = G.degree (Sum.inr a.val) := by
  classical
  have hsum : (∑ b : S, if G.Adj (Sum.inr a.val) (Sum.inr b.val) then (1 : ℕ) else 0) =
      ∑ b : A, if G.Adj (Sum.inr a.val) (Sum.inr b) then (1 : ℕ) else 0 := by
    rw [Finset.sum_coe_sort S (fun b => if G.Adj (Sum.inr a.val) (Sum.inr b) then (1 : ℕ) else 0)]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro b _ hb
    exact if_neg (fun hadj => hb (hclosed a.val a.property b hadj))
  have h₁ := (G.comap (Sum.map id (fun x : S => x.val))).degree_eq_sum_if_adj (R := ℕ) (Sum.inr a)
  have h₂ := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inr a.val)
  simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq] at h₁ h₂
  rw [h₁,h₂,hsum]

/-- A selected reserve changes a base degree by precisely its actual
selected-neighbor count, leaving the prescribed base graph unchanged. -/
theorem selected_reserve_base_degree {B A : Type*} [Fintype B] [DecidableEq B]
    [Fintype A] [DecidableEq A] (G : SimpleGraph (B ⊕ A)) (H : SimpleGraph B)
    (hbase : ∀ x y, G.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) (S : Finset A) (b : B) :
    (G.comap (Sum.map id (fun x : S => x.val))).degree (Sum.inl b) =
      H.degree b+(S.filter (fun a => G.Adj (Sum.inl b) (Sum.inr a))).card := by
  classical
  have h₁ := (G.comap (Sum.map id (fun x : S => x.val))).degree_eq_sum_if_adj (R := ℕ) (Sum.inl b)
  have h₂ := H.degree_eq_sum_if_adj (R := ℕ) b
  simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,hbase] at h₁ h₂
  rw [h₁,h₂]
  congr 1
  rw [Finset.sum_coe_sort S (fun a => if G.Adj (Sum.inl b) (Sum.inr a) then (1 : ℕ) else 0)]
  simp only [← Finset.sum_filter,Finset.sum_const,one_mul,nsmul_eq_mul,mul_one,Nat.cast_id]
end BinaryAdjacencyRank
