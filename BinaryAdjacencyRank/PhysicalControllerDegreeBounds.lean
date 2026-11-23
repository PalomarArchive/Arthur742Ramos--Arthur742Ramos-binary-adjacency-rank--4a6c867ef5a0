module
public import BinaryAdjacencyRank.PhysicalPacketDegreeAssembly
public import BinaryAdjacencyRank.ControllerDegreeBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The actual selected controller degree splits into other controllers,
its own ordinary group, exterior ordinary positions and the selected reserve. -/
theorem physical_controller_degree_formula {C O R V : Type*}
    [Fintype C] [Fintype O] [DecidableEq O] [Fintype R]
    (G : SimpleGraph V) (y : C → V) (x : O → V) (v : R → V) (S : Finset O) (c : C) :
    (G.comap (Sum.elim (Sum.elim y x) v)).degree (.inl (.inl c))=
      (G.comap y).degree c+
      (∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0)+
      (∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0)+
      (∑ r, if G.Adj (y c) (v r) then 1 else 0) := by
  classical
  have hfull := (G.comap (Sum.elim (Sum.elim y x) v)).degree_eq_sum_if_adj (R := ℕ) (.inl (.inl c))
  have hctrl := (G.comap y).degree_eq_sum_if_adj (R := ℕ) c
  simp only [Nat.cast_id] at hfull hctrl
  rw [hfull,hctrl]
  simp only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.elim_inl,Sum.elim_inr]
  have hh := Finset.sum_add_sum_compl S (fun o => if G.Adj (y c) (x o) then (1:ℕ) else 0)
  omega

/-- The sliced own-group estimate, preserved exterior load and calibrated
reserve load bound the actual selected controller defect. All remaining
controller edges are absorbed by the literal controller-position count. -/
theorem physical_controller_degree_error_bound {C O R V : Type*}
    [Fintype C] [Fintype O] [DecidableEq O] [Fintype R]
    (G : SimpleGraph V) (y : C → V) (x : O → V) (v : R → V) (S : Finset O) (c : C)
    (s β p Eown Eexterior Ereserve : ℝ) (d : ℕ)
    (hown : |((∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0):ℕ)-(S.card:ℝ)/2| ≤ Eown)
    (hext : |((∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0):ℕ)-
      ((Fintype.card O:ℝ)-S.card)/2| ≤ Eexterior)
    (hreserve : |((∑ r, if G.Adj (y c) (v r) then 1 else 0):ℕ)-(s/2+β+p)| ≤ Ereserve)
    (htarget : |(d:ℝ)-(((Fintype.card O:ℝ)+Fintype.card C-1)/2+s/2+β+p)| ≤ 1) :
    |(d:ℝ)-(G.comap (Sum.elim (Sum.elim y x) v)).degree (.inl (.inl c))| ≤
      Eown+Eexterior+((Fintype.card C:ℝ)-1)/2+Ereserve+1 := by
  classical
  have hother : ((G.comap y).degree c:ℝ) ≤ (Fintype.card C:ℝ)-1 := by
    have hh : ((G.comap y).degree c:ℝ)+1 ≤ Fintype.card C := by
      exact_mod_cast (Nat.succ_le_of_lt ((G.comap y).degree_lt_card_verts c))
    linarith only [hh]
  have hdegree : ((G.comap (Sum.elim (Sum.elim y x) v)).degree (.inl (.inl c)):ℝ)=
      ((G.comap y).degree c:ℝ)+
      ((∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0):ℕ)+
      ((∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0):ℕ)+
      ((∑ r, if G.Adj (y c) (v r) then 1 else 0):ℕ) := by
    exact_mod_cast physical_controller_degree_formula G y x v S c
  rw [hdegree]
  have hh := controller_degree_error_bound (Fintype.card O) (Fintype.card C) S.card s β p d
    (((∑ o ∈ S, if G.Adj (y c) (x o) then 1 else 0):ℕ):ℝ)
    (((∑ o ∈ Sᶜ, if G.Adj (y c) (x o) then 1 else 0):ℕ):ℝ)
    ((G.comap y).degree c:ℝ)
    (((∑ r, if G.Adj (y c) (v r) then 1 else 0):ℕ):ℝ)
    Eown Eexterior Ereserve hown hext (Nat.cast_nonneg _) hother hreserve htarget
  convert hh using 1 <;> congr 1 <;> ring
end BinaryAdjacencyRank
