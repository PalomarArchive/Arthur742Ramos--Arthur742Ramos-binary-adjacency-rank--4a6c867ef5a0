module
public import BinaryAdjacencyRank.TraceCellTranslation
public import BinaryAdjacencyRank.PhysicalTraceCellCoordinates
public import BinaryAdjacencyRank.FourierMomentMonotonicity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Fourier coefficients of the physical cell subtype with its uniform
law equal those of the original cell, including physical multiplicities. -/
theorem binaryFourier_cell_subtype_univ {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V) (φ : Module.Dual (ZMod 2) E) :
    binaryFourier (fun x : T => f x.val) Finset.univ φ=binaryFourier f T φ := by
  change (∑ x : T, binarySign (φ (f x.val)))/(Fintype.card T:ℝ)=_
  exact uniform_cell_subtype_character_average f T φ

/-- The uniform ambient trace-cell bound gives the precise restricted
exception set required by physical packet replacement after translation. -/
theorem translated_cell_intrinsic_small_fourier {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (T : Finset V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (S : Finset (Module.Dual (ZMod 2) E)) (a : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ T, (u v:E)=f v-a) (δ : ℝ)
    (hsmall : ∀ L : Module.Dual (ZMod 2) E, (∀ h : D, L+h.val ∉ S) →
      |binaryFourier f T L| ≤ δ)
    (ξ : Module.Dual (ZMod 2) D.dualCoannihilator)
    (hξ : ξ ∉ S.image D.dualCoannihilator.dualRestrict) :
    |binaryFourier (fun x : T => u x.val) Finset.univ ξ| ≤ δ := by
  classical
  rw [binaryFourier_cell_subtype_univ,binaryFourier_recentered_subspace_abs f T _ a u hu ξ]
  apply hsmall
  intro h hh
  apply hξ
  refine Finset.mem_image.mpr ⟨Subspace.dualLift D.dualCoannihilator ξ+h.val,hh,?_⟩
  ext w
  change Subspace.dualLift D.dualCoannihilator ξ w.val+h.val w.val=ξ w
  have hz := (Submodule.mem_dualCoannihilator w.val).mp w.property h.val h.property
  rw [hz,add_zero]
  exact Subspace.dualLift_of_subtype w

/-- One common moment exponent controls all larger row blocks in the
actual subtype law. This supplies both half-group and exposed-reference
moments from the literal source dyadic scale. -/
theorem cell_subtype_higher_fourier_moment {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (u : V → E) (T : Finset V) (hT : T.Nonempty) (p q : ℕ) (hpq : p ≤ q) (M : ℝ)
    (hmoment : (∑ ξ : Module.Dual (ZMod 2) E, |binaryFourier u T ξ|^p) ≤ M) :
    (∑ ξ : Module.Dual (ZMod 2) E,
      |binaryFourier (fun x : T => u x.val) Finset.univ ξ|^q) ≤ M := by
  simp_rw [binaryFourier_cell_subtype_univ]
  exact (abs_moment_antitone (binaryFourier u T) (binaryFourier_abs_le_one u T hT) p q hpq).trans hmoment
end BinaryAdjacencyRank
