module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.BinaryRepresentation
public import BinaryAdjacencyRank.FourierGap

public section
open scoped Classical
namespace BinaryAdjacencyRank

/-- Adjacency rows are affine linear functions of the recentered labels. -/
theorem adjacency_eq_trace_record {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))))
    (y x : Fin N) (hx : x ∈ X) :
    G.adjMatrix (ZMod 2) y x =
      traceLinearForm G (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction y
        (recenteredLabels (vertexLabel G) X a ha x) + traceConstant G a y := by
  rw [adjacency_eq_labelForm]
  simp [traceLinearForm, traceConstant, recenteredLabels, hx, map_sub]

/-- A fixed affine trace record gives identical rows on the selected set. -/
theorem trace_record_class_card_le_reg {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))))
    (L : (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction →ₗ[ZMod 2] ZMod 2)
    (c : ZMod 2) :
    (X.filter (fun y => traceLinearForm G _ y = L ∧ traceConstant G a y = c)).card ≤ reg G := by
  apply equal_rows_card_le_reg G X _ (Finset.filter_subset _ _)
  intro u hu v hv w hw
  obtain ⟨_, hLu, hcu⟩ := Finset.mem_filter.mp hu
  obtain ⟨_, hLv, hcv⟩ := Finset.mem_filter.mp hv
  rw [adjacency_eq_trace_record G X a ha u w hw, adjacency_eq_trace_record G X a ha v w hw,
    hLu, hLv, hcu, hcv]

/-- At most two regularity-bounded affine trace classes have a prescribed
linear part. This is the physical multiplicity bound in §2.1. -/
theorem trace_linear_class_card_le_twice_reg {N : ℕ} (G : SimpleGraph (Fin N))
    (X : Finset (Fin N)) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))))
    (L : (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction →ₗ[ZMod 2] ZMod 2) :
    (X.filter (fun y => traceLinearForm G _ y = L)).card ≤ 2 * reg G := by
  let s := X.filter (fun y => traceLinearForm G _ y = L)
  have h₀ := trace_record_class_card_le_reg G X a ha L 0
  have h₁ := trace_record_class_card_le_reg G X a ha L 1
  have hbits : ∀ c : ZMod 2, c ≠ 0 ↔ c = 1 := by decide
  have hsum := s.card_filter_add_card_filter_not (fun y => traceConstant G a y = 0)
  have heq₀ : s.filter (fun y => traceConstant G a y = 0) =
      X.filter (fun y => traceLinearForm G _ y = L ∧ traceConstant G a y = 0) := by
    ext y
    simp [s, and_assoc]
  have heq₁ : s.filter (fun y => traceConstant G a y ≠ 0) =
      X.filter (fun y => traceLinearForm G _ y = L ∧ traceConstant G a y = 1) := by
    ext y
    simp [s, and_assoc, hbits]
  rw [heq₀, heq₁] at hsum
  change s.card ≤ 2 * reg G
  omega

/-- The finite setup at the start of §2: a large saturated physical set,
affine anticoncentration, the recentered spectral gap, and the linear-form
multiplicity estimate, all for the canonical rank-dimensional representation. -/
theorem exists_graph_trace_setup {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hpenalty : lam * (binaryRank G : ℝ) ≤ Real.log N / 10) :
    ∃ (X : Finset (Fin N)) (a : LabelSpace G)
      (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))),
      X.Nonempty ∧
      Real.exp ((9 / 10 : ℝ) * Real.log N) ≤ (X.card : ℝ) ∧
      (∀ v : Fin N, vertexLabel G v ∈
        affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) ↔ v ∈ X) ∧
      (∀ (Q : AffineSubspace (ZMod 2) (LabelSpace G)) (j : ℕ),
        j + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension (vertexLabel G) X →
        ((X.filter (fun v => vertexLabel G v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) ∧
      (∀ L : (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction →ₗ[ZMod 2] ZMod 2,
        L ≠ 0 → |binaryFourier (recenteredLabels (vertexLabel G) X a ha) X L| ≤
          2 * Real.exp (-lam) - 1) ∧
      (∀ L : (affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N)))).direction →ₗ[ZMod 2] ZMod 2,
        (X.filter (fun y => traceLinearForm G _ y = L)).card ≤ 2 * reg G) := by
  obtain ⟨X, hX, hmax, hsat, hsize⟩ := exists_saturated_affine_maximizer (vertexLabel G) lam hlam
  obtain ⟨x₀, hx₀⟩ := hX
  have ha : vertexLabel G x₀ ∈ affineSpan (ZMod 2) (vertexLabel G '' (X : Set (Fin N))) :=
    subset_affineSpan (ZMod 2) _ ⟨x₀, hx₀, rfl⟩
  have hX' : X.Nonempty := ⟨x₀, hx₀⟩
  refine ⟨X, vertexLabel G x₀, ha, hX', ?_, hsat, ?_, ?_, ?_⟩
  · have hxp : (0 : ℝ) < X.card := by exact_mod_cast hX'.card_pos
    have hsz : Real.log N - lam * (binaryRank G : ℝ) ≤ Real.log (X.card : ℝ) := by
      simpa only [Fintype.card_fin, labelSpace_finrank] using hsize
    rw [← Real.exp_log hxp]
    apply Real.exp_le_exp.mpr
    linarith
  · intro Q j hj
    exact affine_restriction_mass_bound (vertexLabel G) lam hlam X hX' hmax Q j hj
  · intro L hL
    exact binaryFourier_gap_recentered (vertexLabel G) lam hlam X hX' hmax _ ha L hL
  · intro L
    exact trace_linear_class_card_le_twice_reg G X _ ha L

end BinaryAdjacencyRank
