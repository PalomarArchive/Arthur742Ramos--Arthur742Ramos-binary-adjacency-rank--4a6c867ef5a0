module
public import BinaryAdjacencyRank.TraceMultiplicity
public import BinaryAdjacencyRank.TraceCells
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Uniform sampling on the actual physical cell subtype has exactly
its physical Fourier average, including repeated ambient label values. -/
theorem uniform_cell_subtype_character_average {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V) (φ : Module.Dual (ZMod 2) E) :
    (∑ x : T, binarySign (φ (f x.val)))/(Fintype.card T:ℝ) = binaryFourier f T φ := by
  rw [Finset.sum_coe_sort T (fun x => binarySign (φ (f x))),Fintype.card_coe]
  rfl

/-- The trace lemma's translated row map retains its exact difference
of original canonical physical labels after both coannihilator embeddings. -/
theorem translated_trace_cell_physical_difference {N : ℕ} (G : SimpleGraph (Fin N))
    (X B : Finset (Fin N)) (hBX : B ⊆ X) (a : LabelSpace G)
    (ha : a ∈ affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))) :
    let U := (affineSpan (ZMod 2) (vertexLabel G '' (X:Set (Fin N)))).direction
    let u := recenteredLabels (vertexLabel G) X a ha
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) U)) (α : Module.Dual (ZMod 2) D)
      (x₀ : Fin N), x₀ ∈ traceCell u B D α →
    ∀ t : Fin N → D.dualCoannihilator,
      (∀ x ∈ traceCell u B D α, (t x).val=u x-u x₀) →
      ∀ x ∈ traceCell u B D α,
        ((t x).val:U).val=vertexLabel G x-vertexLabel G x₀ := by
  dsimp only
  intro D α x₀ hx₀ t ht x hx
  have hxX : x ∈ X := hBX ((mem_traceCell ..).mp hx).1
  have hx₀X : x₀ ∈ X := hBX ((mem_traceCell ..).mp hx₀).1
  rw [ht x hx]
  simp only [Submodule.coe_sub,recenteredLabels,dif_pos hxX,dif_pos hx₀X]
  abel
end BinaryAdjacencyRank
