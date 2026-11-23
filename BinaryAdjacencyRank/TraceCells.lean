module

public import BinaryAdjacencyRank.BinaryCharacters
public import BinaryAdjacencyRank.ProtectedSubspaces

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Membership means that every protected row form has its prescribed trace. -/
theorem mem_traceCell {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (v : V) :
    v ∈ traceCell f X D α ↔ v ∈ X ∧ ∀ L : D, (L : Module.Dual (ZMod 2) E) (f v) = α L := by
  simp only [traceCell, Finset.mem_filter, LinearMap.ext_iff,
    restrictedEvaluation, LinearMap.comp_apply, Module.Dual.eval_apply, Submodule.subtype_apply]

/-- Character orthogonality gives the exact indicator of a prescribed trace.
The physical vertex is not assumed to be determined by its label. -/
theorem trace_indicator_sum {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (α : Module.Dual (ZMod 2) D) (u : E) :
    ∑ h : D, binarySign (α h) * binarySign ((h : Module.Dual (ZMod 2) E) u) =
      if restrictedEvaluation D u = α then (Fintype.card D : ℝ) else 0 := by
  calc
    _ = ∑ h : D, binarySign ((restrictedEvaluation D u - α) h) := by
      apply Finset.sum_congr rfl
      intro h _
      change binarySign (α h) * binarySign (h.val u) = binarySign (h.val u - α h)
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, binarySign_add, mul_comm]
    _ = _ := by
      simpa only [sub_eq_zero] using sum_binarySign_linear (E := D) (restrictedEvaluation D u - α)


/-- Counting-measure Fourier expansion of a trace cell. The normalization
uses the number of row forms, not the ambient number of physical vertices. -/
theorem traceCell_character_expansion {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) (L : Module.Dual (ZMod 2) E) :
    (Fintype.card D : ℝ) * (∑ v ∈ traceCell f X D α, binarySign (L (f v))) =
      ∑ h : D, binarySign (α h) * ∑ v ∈ X, binarySign ((L + h.val) (f v)) := by
  calc
    _ = ∑ v ∈ X, binarySign (L (f v)) *
        (if restrictedEvaluation D (f v) = α then (Fintype.card D : ℝ) else 0) := by
      simp only [traceCell, Finset.sum_filter]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs <;> simp [mul_comm]
    _ = ∑ v ∈ X, binarySign (L (f v)) *
        ∑ h : D, binarySign (α h) * binarySign (h.val (f v)) := by
      simp only [trace_indicator_sum]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro v _
      simp only [LinearMap.add_apply, binarySign_add]
      ring

/-- Exact normalized numerator for the Fourier transform conditional on a
trace cell. This identity is valid even when the cell is empty. -/
theorem traceCell_fourier_numerator {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) (L : Module.Dual (ZMod 2) E) :
    (Fintype.card D : ℝ) * (∑ v ∈ traceCell f X D α, binarySign (L (f v))) / X.card =
      ∑ h : D, binarySign (α h) * binaryFourier f X (L + h.val) := by
  rw [traceCell_character_expansion, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro h _
  change (binarySign (α h) * ∑ v ∈ X, binarySign ((L + h.val) (f v))) / X.card =
    binarySign (α h) * ((∑ v ∈ X, binarySign ((L + h.val) (f v))) / X.card)
  ring

/-- Exact trace-cell mass expansion, with counting of physical positions. -/
theorem traceCell_mass_expansion {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) :
    (Fintype.card D : ℝ) * (traceCell f X D α).card / X.card =
      ∑ h : D, binarySign (α h) * binaryFourier f X h.val := by
  have h := traceCell_fourier_numerator f X D α 0
  simpa only [LinearMap.zero_apply, binarySign, ite_true, Finset.sum_const,
    nsmul_eq_mul, mul_one, zero_add] using h

end BinaryAdjacencyRank
