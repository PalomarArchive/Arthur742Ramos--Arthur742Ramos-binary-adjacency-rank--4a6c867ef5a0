module

public import BinaryAdjacencyRank.TraceCellGap

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A functional that is constant on a nonempty physical set has the
corresponding binary Fourier coefficient exactly equal to its sign. -/
theorem binaryFourier_of_constant {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (L : Module.Dual (ZMod 2) E)
    (c : ZMod 2) (hconst : ∀ v ∈ X, L (f v) = c) :
    binaryFourier f X L = binarySign c := by
  have hn : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  change (∑ v ∈ X, binarySign (L (f v))) / X.card = binarySign c
  have hs : (∑ v ∈ X, binarySign (L (f v))) = ∑ _ ∈ X, binarySign c :=
    Finset.sum_congr rfl (fun v hv => congrArg binarySign (hconst v hv))
  rw [hs, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The trace constraints specify exactly a coset of the common annihilator,
provided one physical label in that trace cell is fixed. -/
theorem traceCell_fiber_iff {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (v₀ : V) (hv₀ : v₀ ∈ traceCell f X D α) (u : E) :
    restrictedEvaluation D u = α ↔
      u ∈ AffineSubspace.mk' (f v₀) D.dualCoannihilator := by
  have htrace := (mem_traceCell f X D α v₀).mp hv₀ |>.2
  change restrictedEvaluation D u = α ↔ u - f v₀ ∈ D.dualCoannihilator
  rw [LinearMap.ext_iff, Submodule.mem_dualCoannihilator]
  constructor
  · intro h L hL
    have ht := h ⟨L, hL⟩
    change L u = α ⟨L, hL⟩ at ht
    simp only [map_sub, ht, htrace ⟨L, hL⟩, sub_self]
  · intro h L
    have hz := h L.val L.property
    rw [map_sub, htrace L, sub_eq_zero] at hz
    exact hz

/-- A strict nontrivial-character gap forces the physical trace labels to
have the entire prescribed affine hull. No injectivity of labels is used. -/
theorem traceCell_affineSpan_eq {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (v₀ : V) (hv₀ : v₀ ∈ traceCell f X D α)
    (hgap : ∀ L ∉ D, |binaryFourier f (traceCell f X D α) L| < 1) :
    affineSpan (ZMod 2) (f '' (traceCell f X D α : Set V)) =
      AffineSubspace.mk' (f v₀) D.dualCoannihilator := by
  let T := traceCell f X D α
  let P := affineSpan (ZMod 2) (f '' (T : Set V))
  let W := D.dualCoannihilator
  have hp₀ : f v₀ ∈ P := subset_affineSpan (ZMod 2) _ ⟨v₀, hv₀, rfl⟩
  have hsub : P ≤ AffineSubspace.mk' (f v₀) W := by
    apply affineSpan_le.mpr
    rintro u ⟨v, hv, rfl⟩
    apply (traceCell_fiber_iff f X D α v₀ hv₀ (f v)).mp
    exact (Finset.mem_filter.mp hv).2
  have hann : P.direction.dualAnnihilator ≤ D := by
    intro L hL
    by_contra hLD
    have hconst (v : V) (hv : v ∈ T) : L (f v) = L (f v₀) := by
      have hpv : f v ∈ P := subset_affineSpan (ZMod 2) _ ⟨v, hv, rfl⟩
      have hd : f v - f v₀ ∈ P.direction := AffineSubspace.vsub_mem_direction hpv hp₀
      have hz := ((Submodule.mem_dualAnnihilator L).mp hL) (f v - f v₀) hd
      rwa [map_sub, sub_eq_zero] at hz
    have hFourier := binaryFourier_of_constant f T ⟨v₀, hv₀⟩ L (L (f v₀)) hconst
    have hbad := hgap L hLD
    rw [hFourier, binarySign_abs] at hbad
    exact (lt_irrefl (1 : ℝ)) hbad
  have hdir : P.direction = W := by
    apply le_antisymm
    · have hh := AffineSubspace.direction_le hsub
      simpa only [AffineSubspace.direction_mk'] using hh
    · intro w hw
      apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff P.direction w).mp
      intro L hL
      exact (Submodule.mem_dualCoannihilator w).mp hw L (hann hL)
  apply SetLike.ext
  intro u
  change u ∈ P ↔ u ∈ AffineSubspace.mk' (f v₀) W
  rw [AffineSubspace.mem_mk']
  have hmem := P.vadd_mem_iff_mem_direction (u - f v₀) hp₀
  simpa only [vadd_eq_add, vsub_eq_sub, sub_add_cancel, hdir] using hmem

end BinaryAdjacencyRank
