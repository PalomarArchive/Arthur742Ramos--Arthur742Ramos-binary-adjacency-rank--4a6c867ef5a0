module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- If every non-controller vertex already has the even target degree,
handshaking makes the remaining controller defect total even. -/
theorem even_controller_defect_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (controllers : Finset V) (d : ℕ) (hd : Even d)
    (hfixed : ∀ v, v ∉ controllers → G.degree v = d) :
    Even (∑ v ∈ controllers, ((d : ℤ)-(G.degree v : ℤ))) := by
  classical
  have hs : (∑ v ∈ controllers, ((d : ℤ)-(G.degree v : ℤ))) =
      ∑ v : V, ((d : ℤ)-(G.degree v : ℤ)) := by
    apply Finset.sum_subset (Finset.subset_univ controllers)
    intro v _ hv
    rw [hfixed v hv,sub_self]
  have hg : (∑ v : V, (G.degree v : ℤ)) = 2*(G.edgeFinset.card : ℤ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hs,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hg]
  obtain ⟨r,hr⟩ := hd
  refine ⟨(Fintype.card V : ℤ)*r-G.edgeFinset.card,?_⟩
  rw [hr]
  push_cast
  ring
end BinaryAdjacencyRank
