module

public import BinaryAdjacencyRank.Foundations

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An injective vertex map preserves the literal induced degree on its
image. This links the manuscript's finite-set convention to graph comap. -/
theorem degreeOn_comap_image {M N : ℕ} (G : SimpleGraph (Fin N))
    (ι : Fin M → Fin N) (hι : Function.Injective ι) (s : Finset (Fin M)) (v : Fin M) :
    degreeOn (G.comap ι) s v = degreeOn G (s.image ι) (ι v) := by
  simp only [degreeOn, Finset.filter_image, SimpleGraph.comap_adj,
    Finset.card_image_of_injective _ hι]

/-- A regular induced subgraph remains regular under an injective vertex
map into the ambient graph. -/
theorem isRegularOn_comap_image {M N : ℕ} (G : SimpleGraph (Fin N))
    (ι : Fin M → Fin N) (hι : Function.Injective ι) (s : Finset (Fin M))
    (hs : IsRegularOn (G.comap ι) s) : IsRegularOn G (s.image ι) := by
  obtain ⟨d, hd⟩ := hs
  refine ⟨d, ?_⟩
  intro v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  rw [← degreeOn_comap_image G ι hι s w]
  exact hd w hw

/-- Regular induced order is monotone under an injective vertex map. -/
theorem reg_comap_le {M N : ℕ} (G : SimpleGraph (Fin N))
    (ι : Fin M → Fin N) (hι : Function.Injective ι) : reg (G.comap ι) ≤ reg G := by
  apply Finset.sup_le
  intro s hs
  have hreg : IsRegularOn (G.comap ι) s := (Finset.mem_filter.mp hs).2
  have hh := card_le_reg G (isRegularOn_comap_image G ι hι s hreg)
  simpa only [Finset.card_image_of_injective _ hι] using hh

/-- The pullback graph's adjacency matrix is exactly the corresponding
submatrix, including the zero diagonal. -/
theorem adjMatrix_comap {M N : ℕ} (G : SimpleGraph (Fin N)) (ι : Fin M → Fin N) :
    (G.comap ι).adjMatrix (ZMod 2) = (G.adjMatrix (ZMod 2)).submatrix ι ι := by
  ext v w
  simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, Matrix.submatrix_apply]

/-- Binary adjacency rank cannot increase on a vertex restriction. -/
theorem binaryRank_comap_le {M N : ℕ} (G : SimpleGraph (Fin N)) (ι : Fin M → Fin N) :
    binaryRank (G.comap ι) ≤ binaryRank G := by
  unfold binaryRank
  calc
    _ = ((G.adjMatrix (ZMod 2)).submatrix ι ι).rank := by
      apply congrArg Matrix.rank
      ext v w
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, Matrix.submatrix_apply]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

/-- Relabeling a chosen vertex set by Fin preserves its exact binary rank. -/
theorem binaryRank_comap_eq_rankOn {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (e : Fin s.card ≃ {x // x ∈ s}) :
    binaryRank (G.comap (fun i => (e i).val)) = binaryRankOn G s := by
  unfold binaryRank binaryRankOn
  calc
    _ = (((G.adjMatrix (ZMod 2)).submatrix (fun v : {x // x ∈ s} => v.val)
        (fun v : {x // x ∈ s} => v.val)).submatrix e e).rank := by
      apply congrArg Matrix.rank
      ext v w
      simp [SimpleGraph.adjMatrix_apply, SimpleGraph.comap_adj, Matrix.submatrix_apply]
    _ = _ := Matrix.rank_submatrix _ e e

/-- The finite-set degree equals the ordinary degree in the induced graph
on that finite set after relabeling. -/
theorem degreeOn_eq_comap_degree {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (e : Fin s.card ≃ {x // x ∈ s}) (v : Fin s.card) :
    degreeOn G s (e v).val = (G.comap (fun i => (e i).val)).degree v := by
  have hι : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have himage : Finset.univ.image (fun i => (e i).val) = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hh := degreeOn_comap_image G (fun i => (e i).val) hι Finset.univ v
  rw [himage] at hh
  rw [← hh]
  simp [degreeOn, SimpleGraph.degree, SimpleGraph.neighborFinset]

end BinaryAdjacencyRank
