module
public import BinaryAdjacencyRank.GraphRestrictions
public import BinaryAdjacencyRank.ControllerDefectParity
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An injective physical filling preserves the ordinary degree of its
selected position graph, for any finite type of positions. -/
theorem degreeOn_image_eq_comap_degree_fintype {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (G : SimpleGraph (Fin N)) (f : V → Fin N) (hf : Function.Injective f) (v : V) :
    degreeOn G (Finset.univ.image f) (f v) = (G.comap f).degree v := by
  classical
  simp only [degreeOn,Finset.filter_image,Finset.card_image_of_injective _ hf]
  simp [SimpleGraph.degree,SimpleGraph.neighborFinset,SimpleGraph.comap_adj]

/-- A regular position graph on distinct physical vertices supplies its
full cardinality to the ambient graph's regular induced order. -/
theorem regular_comap_order_le_reg {V : Type*} [Fintype V] [DecidableEq V]
    {N : ℕ} (G : SimpleGraph (Fin N)) (f : V → Fin N) (hf : Function.Injective f)
    (d : ℕ) (hdegree : ∀ v, (G.comap f).degree v = d) : Fintype.card V ≤ reg G := by
  classical
  have hs : IsRegularOn G (Finset.univ.image f) := by
    refine ⟨d,?_⟩
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    rw [degreeOn_image_eq_comap_degree_fintype G f hf]
    exact hdegree v
  have hh := card_le_reg G hs
  simpa only [Finset.card_image_of_injective _ hf,Finset.card_univ] using hh

/-- Once every non-controller has the even target degree, a physical
reserve correcting all bounded even-total controller defects produces an
actual regular induced subgraph of the full selected order. -/
theorem regular_induced_order_of_even_controller_correction {V C : Type*}
    [Fintype V] [DecidableEq V] {N : ℕ} (G : SimpleGraph (Fin N))
    (f : C → V → Fin N) (hf : ∀ c, Function.Injective (f c)) (baseline : C)
    (controllers : Finset V) (d : ℕ) (hd : Even d) (M : ℝ)
    (hfixed : ∀ c v, v ∉ controllers → (G.comap (f c)).degree v = d)
    (herror : ∀ v ∈ controllers, |(((d : ℤ)-(G.comap (f baseline)).degree v : ℤ) : ℝ)| ≤ M)
    (hcorrection : ∀ u : controllers → ℤ, Even (∑ v, u v) →
      (∀ v, |(u v : ℝ)| ≤ M) →
      ∃ c, ∀ v : controllers, ((G.comap (f c)).degree v.val : ℤ) =
        ((G.comap (f baseline)).degree v.val : ℤ)+u v) :
    Fintype.card V ≤ reg G := by
  classical
  let u : controllers → ℤ := fun v => (d : ℤ)-(G.comap (f baseline)).degree v.val
  have heven : Even (∑ v : controllers, u v) := by
    rw [Finset.sum_coe_sort controllers (fun v => (d : ℤ)-(G.comap (f baseline)).degree v)]
    exact even_controller_defect_sum (G.comap (f baseline)) controllers d hd (hfixed baseline)
  obtain ⟨c,hc⟩ := hcorrection u heven (fun v => by simpa only [u] using herror v.val v.property)
  apply regular_comap_order_le_reg G (f c) (hf c) d
  intro v
  by_cases hv : v ∈ controllers
  · have hh := hc ⟨v,hv⟩
    dsimp only [u] at hh
    exact_mod_cast (show ((G.comap (f c)).degree v : ℤ) = d by linarith only [hh])
  · exact hfixed c v hv
end BinaryAdjacencyRank
