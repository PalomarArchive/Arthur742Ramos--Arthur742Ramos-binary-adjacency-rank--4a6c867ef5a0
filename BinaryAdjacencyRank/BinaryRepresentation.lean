module

public import BinaryAdjacencyRank.DensityIncrement
public import BinaryAdjacencyRank.RepresentationDefinitions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.Algebra.CharP.Two

public section
open scoped Classical BigOperators
open Matrix
namespace BinaryAdjacencyRank

/-- A symmetric zero-diagonal adjacency matrix is alternating over the binary
field, including at vectors other than the coordinate basis vectors. -/
theorem adjacencyForm_isAlt {N : ℕ} (G : SimpleGraph (Fin N)) :
    (adjacencyForm G).IsAlt := by
  intro x
  rw [adjacencyForm, Matrix.toBilin'_apply, ← Finset.sum_product']
  apply Finset.sum_ninvolution (g := Prod.swap)
  · rintro ⟨i, j⟩
    have hs : G.adjMatrix (ZMod 2) j i = G.adjMatrix (ZMod 2) i j := by
      simp [SimpleGraph.adjMatrix, G.adj_comm]
    change x i * G.adjMatrix (ZMod 2) i j * x j +
      x j * G.adjMatrix (ZMod 2) j i * x i = 0
    rw [hs]
    have hterm : x j * G.adjMatrix (ZMod 2) i j * x i =
        x i * G.adjMatrix (ZMod 2) i j * x j := by ring
    rw [hterm]
    exact CharTwo.add_self_eq_zero _
  · rintro ⟨i, j⟩ hn heq
    have hij : i = j := congrArg Prod.snd heq
    exact hn (by simp [hij])
  · intro p
    exact Finset.mem_univ _
  · intro p
    exact Prod.swap_swap p


/-- Its radical agrees with the kernel of the adjacency linear map. -/
theorem adjacencyForm_ker_eq {N : ℕ} (G : SimpleGraph (Fin N)) :
    LinearMap.ker (adjacencyForm G) = LinearMap.ker (G.adjMatrix (ZMod 2)).mulVecLin := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    ext i
    have he := congrArg (fun B => B (Pi.single i 1)) hx
    have hs := (adjacencyForm_isSymm G).eq x (Pi.single i 1)
    rw [hs] at he
    simpa [adjacencyForm, Matrix.toBilin'_apply', Matrix.mulVecLin_apply] using he
  · intro hx
    apply LinearMap.ext
    intro y
    change adjacencyForm G x y = 0
    rw [(adjacencyForm_isSymm G).eq x y]
    rw [adjacencyForm, Matrix.toBilin'_apply']
    simp only [show (G.adjMatrix (ZMod 2)) *ᵥ x = 0 from hx, dotProduct_zero]


/-- Quotient labels have dimension exactly the binary adjacency rank. -/
theorem labelSpace_finrank {N : ℕ} (G : SimpleGraph (Fin N)) :
    Module.finrank (ZMod 2) (LabelSpace G) = binaryRank G := by
  change Module.finrank (ZMod 2) ((Fin N → ZMod 2) ⧸ LinearMap.ker (adjacencyForm G)) = _
  rw [adjacencyForm_ker_eq]
  exact (G.adjMatrix (ZMod 2)).mulVecLin.quotKerEquivRange.finrank_eq


/-- The induced form agrees with the original form on representatives. -/
theorem labelForm_mk {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N → ZMod 2) :
    labelForm G (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = adjacencyForm G x y := rfl


/-- Alternation descends to the quotient. -/
theorem labelForm_isAlt {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).IsAlt := by
  intro q
  refine Submodule.Quotient.induction_on _ q (fun x => ?_)
  exact adjacencyForm_isAlt G x


/-- Symmetry descends to the quotient. -/
theorem labelForm_isSymm {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).IsSymm := by
  constructor
  intro q r
  refine Submodule.Quotient.induction_on _ q (fun x => ?_)
  refine Submodule.Quotient.induction_on _ r (fun y => ?_)
  exact (adjacencyForm_isSymm G).eq x y


/-- Removing precisely the radical makes the induced form nondegenerate. -/
theorem labelForm_nondegenerate {N : ℕ} (G : SimpleGraph (Fin N)) :
    (labelForm G).Nondegenerate := by
  have hleft : ∀ q : LabelSpace G, (∀ r, labelForm G q r = 0) → q = 0 := by
    intro q
    refine Submodule.Quotient.induction_on _ q (fun x => ?_)
    intro hx
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    change adjacencyForm G x = 0
    apply LinearMap.ext
    intro y
    exact hx (Submodule.Quotient.mk y)
  refine ⟨hleft, fun q hq => hleft q (fun r => ?_)⟩
  rw [(labelForm_isSymm G).eq q r]
  exact hq r


/-- Equation (2.1): the binary labels recover every adjacency entry exactly. -/
theorem adjacency_eq_labelForm {N : ℕ} (G : SimpleGraph (Fin N)) (x y : Fin N) :
    G.adjMatrix (ZMod 2) x y = labelForm G (vertexLabel G x) (vertexLabel G y) := by
  exact (Matrix.toBilin'_single (G.adjMatrix (ZMod 2)) x y).symm


/-- The zero-sum degree congruence now applies to the constructed labels,
without assuming an external bilinear representation. -/
theorem zero_sum_labels_even_degrees {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (hs : ∑ y ∈ s, vertexLabel G y = 0) (x : Fin N) :
    Even (degreeOn G s x) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  exact degreeOn_eq_zero_mod_two G (labelForm G) (vertexLabel G)
    (adjacency_eq_labelForm G) s hs x


/-- The large affine restriction of §2.1 for the canonical graph labels.
The penalty uses the actual adjacency rank, not an unrelated ambient parameter. -/
theorem exists_graph_affine_restriction {N : ℕ} [NeZero N]
    (G : SimpleGraph (Fin N)) (lam : ℝ) (hlam : 0 ≤ lam)
    (hpenalty : lam * (binaryRank G : ℝ) ≤ Real.log N / 10) :
    ∃ X : Finset (Fin N), X.Nonempty ∧
      Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
      (∀ v : Fin N, vertexLabel G v ∈
        affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
      (∀ (Q : AffineSubspace (ZMod 2) (LabelSpace G)) (j : ℕ),
        j + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension (vertexLabel G) X →
        ((X.filter (fun v => vertexLabel G v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) := by
  have hp : lam * Module.finrank (ZMod 2) (LabelSpace G) ≤ Real.log (Fintype.card (Fin N) : ℝ) / 10 := by
    simpa [labelSpace_finrank] using hpenalty
  simpa only [Fintype.card_fin] using exists_large_affine_restriction (vertexLabel G) lam hlam hp


/-- A collection of vertices with identical rows on a containing set is
independent. Its full physical cardinality is bounded by reg(G). -/
theorem equal_rows_card_le_reg {N : ℕ} (G : SimpleGraph (Fin N))
    (X s : Finset (Fin N)) (hsX : s ⊆ X)
    (hrows : ∀ u ∈ s, ∀ v ∈ s, ∀ w ∈ X,
      G.adjMatrix (ZMod 2) u w = G.adjMatrix (ZMod 2) v w) :
    s.card ≤ reg G := by
  apply card_le_reg
  apply isRegularOn_of_independent
  intro u hu v hv hadj
  have heq := hrows u hu v hv v (hsX hv)
  simpa [SimpleGraph.adjMatrix, hadj] using heq


/-- Equal canonical labels give an independent set, with all multiplicities
counted as distinct physical vertices. -/
theorem equal_labels_card_le_reg {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (u : LabelSpace G)
    (hlabels : ∀ v ∈ s, vertexLabel G v = u) : s.card ≤ reg G := by
  apply equal_rows_card_le_reg G s s (Finset.Subset.refl _)
  intro v hv w hw z _
  rw [adjacency_eq_labelForm, adjacency_eq_labelForm, hlabels v hv, hlabels w hw]

end BinaryAdjacencyRank
