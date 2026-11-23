module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal adjacency row sum into an injectively filled selection
is exactly the selected graph degree reduced modulo two. -/
theorem selected_adjacency_row_sum {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V] (G : SimpleGraph V) (f : A → V)
    (hf : Function.Injective f) (a : A) :
    (∑ v ∈ Finset.univ.image f, G.adjMatrix (ZMod 2) (f a) v) =
      ((G.comap f).degree a : ZMod 2) := by
  classical
  have hd := (G.comap f).degree_eq_sum_if_adj (R := ZMod 2) a
  rw [Finset.sum_image]
  · simpa only [SimpleGraph.adjMatrix_apply,SimpleGraph.comap_adj] using hd.symm
  · intro x _ y _ h
    exact hf h

/-- An even selected reserve degree supplies the completed-row baseline
parity assumption, independently of all main vertex degrees. -/
theorem even_selected_degree_adjacency_row_zero {A V : Type*} [Fintype A] [Fintype V]
    [DecidableEq A] [DecidableEq V] (G : SimpleGraph V) (f : A → V)
    (hf : Function.Injective f) (a : A) (hd : Even ((G.comap f).degree a)) :
    (∑ v ∈ Finset.univ.image f, G.adjMatrix (ZMod 2) (f a) v) = 0 := by
  rw [selected_adjacency_row_sum G f hf]
  exact ZMod.natCast_eq_zero_iff_even.mpr hd
end BinaryAdjacencyRank
