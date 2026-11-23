module

public import BinaryAdjacencyRank.TraceCellGap

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Recentring a physical law in a subspace changes Fourier coefficients only
by a binary sign after lifting a subspace character to the ambient space. -/
theorem binaryFourier_recentered_subspace {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (U : Submodule (ZMod 2) E) (a : E) (u : V → U)
    (hu : ∀ v ∈ X, (u v : E) = f v - a) (L : Module.Dual (ZMod 2) U) :
    binaryFourier u X L = binarySign (Subspace.dualLift U L a) * binaryFourier f X (Subspace.dualLift U L) := by
  have hterm (v : V) (hv : v ∈ X) : binarySign (L (u v)) =
      binarySign (Subspace.dualLift U L a) * binarySign (Subspace.dualLift U L (f v)) := by
    rw [← Subspace.dualLift_of_subtype (φ := L) (u v), hu v hv, map_sub,
      sub_eq_add_neg, ZMod.neg_eq_self_mod_two, binarySign_add, mul_comm]
  change (∑ v ∈ X, binarySign (L (u v))) / X.card =
    binarySign (Subspace.dualLift U L a) * ((∑ v ∈ X, binarySign (Subspace.dualLift U L (f v))) / X.card)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- In particular, the lifted and recentered character magnitudes agree. -/
theorem binaryFourier_recentered_subspace_abs {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (U : Submodule (ZMod 2) E) (a : E) (u : V → U)
    (hu : ∀ v ∈ X, (u v : E) = f v - a) (L : Module.Dual (ZMod 2) U) :
    |binaryFourier u X L| = |binaryFourier f X (Subspace.dualLift U L)| := by
  rw [binaryFourier_recentered_subspace f X U a u hu L, abs_mul, binarySign_abs, one_mul]

/-- A nonzero character on the annihilator lifts to an ambient form outside
D. This is the precise meaning of a nontrivial translated-cell character. -/
theorem dualLift_annihilator_not_mem {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (L : Module.Dual (ZMod 2) D.dualCoannihilator) (hL : L ≠ 0) :
    Subspace.dualLift D.dualCoannihilator L ∉ D := by
  intro hmem
  apply hL
  apply LinearMap.ext
  intro w
  have hz := (Submodule.mem_dualCoannihilator w.val).mp w.property
    (Subspace.dualLift D.dualCoannihilator L) hmem
  simpa only [Subspace.dualLift_of_subtype, LinearMap.zero_apply] using hz

/-- The explicit protected-cell gap holds for every nontrivial character of
its translated parallel space, with the physical multiplicities unchanged. -/
theorem traceCell_translated_fourier_gap {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ M ≠ 0, |binaryFourier f X M| ≤ γ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f X D α, (u v : E) = f v - a)
    (L : Module.Dual (ZMod 2) D.dualCoannihilator) (hL : L ≠ 0) :
    |binaryFourier u (traceCell f X D α) L| ≤
      (γ + (Fintype.card D : ℝ) * δ) / (1 - (Fintype.card D : ℝ) * δ) := by
  rw [binaryFourier_recentered_subspace_abs f (traceCell f X D α) _ a u hu L]
  exact traceCell_fourier_gap f X hX D S hD hS α γ δ hγ hδ hgap hsmall herror
    (Subspace.dualLift D.dualCoannihilator L) (dualLift_annihilator_not_mem D L hL)

end BinaryAdjacencyRank
