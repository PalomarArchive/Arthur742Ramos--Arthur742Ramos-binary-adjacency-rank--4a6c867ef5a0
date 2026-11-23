module

public import BinaryAdjacencyRank.TraceCellTranslation
public import BinaryAdjacencyRank.BinarySpectrum

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every large intrinsic character of a translated trace cell is the
restriction of an original spectrum form. This identifies a common finite
exception set on the parallel space without discarding physical repeats. -/
theorem traceCell_large_character_restricts_spectrum {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f X D α, (u v : E) = f v - a)
    (L : Module.Dual (ZMod 2) D.dualCoannihilator)
    (hlarge : (Fintype.card D : ℝ) * δ / (1 - (Fintype.card D : ℝ) * δ) <
      |binaryFourier u (traceCell f X D α) L|) :
    ∃ s ∈ S, s.comp D.dualCoannihilator.subtype = L := by
  by_contra h
  let lift := Subspace.dualLift D.dualCoannihilator L
  have havoid (d : D) : lift + d.val ∉ S := by
    intro hs
    apply h
    refine ⟨lift + d.val, hs, ?_⟩
    apply LinearMap.ext
    intro w
    change lift (w : E) + d.val (w : E) = L w
    have hd := (Submodule.mem_dualCoannihilator w.val).mp w.property d.val d.property
    rw [hd, add_zero]
    exact Subspace.dualLift_of_subtype w
  have hb := traceCell_fourier_small f X hX D S hD hS α δ hδ hsmall herror lift havoid
  have heq := binaryFourier_recentered_subspace_abs f (traceCell f X D α) D.dualCoannihilator a u hu L
  have hh : |binaryFourier u (traceCell f X D α) L| ≤
      (Fintype.card D : ℝ) * δ / (1 - (Fintype.card D : ℝ) * δ) := by
    simpa only [heq] using hb
  exact (not_lt_of_ge hh) hlarge

/-- The intrinsic trace-cell spectrum is contained in the restriction
image of S, so its cardinality does not grow when conditioning. -/
theorem traceCell_intrinsic_spectrum_card_le {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ η : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (hη : (Fintype.card D : ℝ) * δ / (1 - (Fintype.card D : ℝ) * δ) < η)
    (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f X D α, (u v : E) = f v - a) :
    (binarySpectrum u (traceCell f X D α) η).card ≤ S.card := by
  let T := S.image (fun s => s.comp D.dualCoannihilator.subtype)
  have hsub : binarySpectrum u (traceCell f X D α) η ⊆ T := by
    intro L hL
    have hl := (mem_binarySpectrum u (traceCell f X D α) η L).mp hL
    obtain ⟨s, hs, heq⟩ := traceCell_large_character_restricts_spectrum f X hX D S hD hS α δ hδ
      hsmall herror a u hu L (hη.trans_le hl)
    exact Finset.mem_image.mpr ⟨s, hs, heq⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

end BinaryAdjacencyRank
