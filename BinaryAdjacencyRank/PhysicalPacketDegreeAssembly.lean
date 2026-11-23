module
public import BinaryAdjacencyRank.PacketDegreeAssembly
public import BinaryAdjacencyRank.GraphRestrictions
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The actual selected ordinary degree is the fixed ordinary/reserve
part plus the sum of its loads into the physical controller packets. -/
theorem physical_packet_ordinary_degree_formula {J K O R V : Type*}
    [Fintype J] [Fintype K] [Fintype O] [Fintype R]
    (G : SimpleGraph V) (y : J → K → V) (x : O → V) (v : R → V) (o : O) :
    (G.comap (Sum.elim (Sum.elim (fun c : J × K => y c.1 c.2) x) v)).degree (.inl (.inr o))=
      ((∑ o', if G.Adj (x o) (x o') then 1 else 0)+
        (∑ r, if G.Adj (x o) (v r) then 1 else 0))+
      ∑ j, ∑ k, if G.Adj (x o) (y j k) then 1 else 0 := by
  classical
  have hdeg := (G.comap (Sum.elim (Sum.elim (fun c : J × K => y c.1 c.2) x) v)).degree_eq_sum_if_adj
    (R := ℕ) (Sum.inl (Sum.inr o))
  simp only [Nat.cast_id] at hdeg
  rw [hdeg]
  simp only [Nat.cast_id,Fintype.sum_sum_type,Fintype.sum_prod_type,SimpleGraph.comap_adj,
    Sum.elim_inl,Sum.elim_inr]
  omega

/-- Choosing all physical controller packets simultaneously fixes every
ordinary degree, since each non-own packet retains its exterior load.
The reference and replacement graphs use the same ordinary and reserve vertices. -/
theorem physical_simultaneous_packet_ordinary_degrees {J K O R V : Type*}
    [Fintype J] [DecidableEq J] [Fintype K] [Fintype O] [Fintype R]
    (G : SimpleGraph V) (y₀ y : J → K → V) (x : O → V) (v : R → V)
    (group : O → J) (d : ℕ)
    (hfeasible : ∀ o,
      (G.comap (Sum.elim (Sum.elim (fun c : J × K => y₀ c.1 c.2) x) v)).degree (.inl (.inr o)) ≤
        (∑ k, if G.Adj (x o) (y₀ (group o) k) then 1 else 0)+d)
    (hown : ∀ o, (∑ k, if G.Adj (x o) (y (group o) k) then 1 else 0)=
      (∑ k, if G.Adj (x o) (y₀ (group o) k) then 1 else 0)+d-
        (G.comap (Sum.elim (Sum.elim (fun c : J × K => y₀ c.1 c.2) x) v)).degree (.inl (.inr o)))
    (hexterior : ∀ o j, j ≠ group o →
      (∑ k, if G.Adj (x o) (y j k) then 1 else 0)=
        (∑ k, if G.Adj (x o) (y₀ j k) then 1 else 0)) :
    ∀ o, (G.comap (Sum.elim (Sum.elim (fun c : J × K => y c.1 c.2) x) v)).degree (.inl (.inr o))=d := by
  classical
  let fixed : O → ℕ := fun o =>
    (∑ o', if G.Adj (x o) (x o') then 1 else 0)+(∑ r, if G.Adj (x o) (v r) then 1 else 0)
  let oldLoad : O → J → ℕ := fun o j => ∑ k, if G.Adj (x o) (y₀ j k) then 1 else 0
  let newLoad : O → J → ℕ := fun o j => ∑ k, if G.Adj (x o) (y j k) then 1 else 0
  have hold (o : O) := physical_packet_ordinary_degree_formula G y₀ x v o
  have hnew (o : O) := physical_packet_ordinary_degree_formula G y x v o
  have hfeas : ∀ o, fixed o+(∑ j, oldLoad o j) ≤ oldLoad o (group o)+d := by
    intro o
    simpa only [physical_packet_ordinary_degree_formula,fixed,oldLoad] using hfeasible o
  have hown' : ∀ o, newLoad o (group o)=oldLoad o (group o)+d-(fixed o+(∑ j, oldLoad o j)) := by
    intro o
    simpa only [physical_packet_ordinary_degree_formula,fixed,oldLoad,newLoad] using hown o
  have hh := simultaneous_packet_ordinary_degrees group fixed oldLoad newLoad d hfeas hown' hexterior
  intro o
  rw [hnew]
  exact hh o
end BinaryAdjacencyRank
