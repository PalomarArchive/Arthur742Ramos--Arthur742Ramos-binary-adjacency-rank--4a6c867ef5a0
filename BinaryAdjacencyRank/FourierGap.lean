module

public import BinaryAdjacencyRank.FourierDefinitions
public import Mathlib.LinearAlgebra.Dual.Lemmas

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The binary Fourier coefficient is the difference of the two trace-cell masses. -/
theorem binaryFourier_eq_mass_difference {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (L : E →ₗ[ZMod 2] ZMod 2) :
    binaryFourier f X L =
      ((X.filter (fun v => L (f v) = 0)).card : ℝ) / X.card -
      ((X.filter (fun v => L (f v) ≠ 0)).card : ℝ) / X.card := by
  unfold binaryFourier
  rw [← sub_div]
  congr 1
  simp [Finset.sum_ite, sub_eq_add_neg]


/-- Bounds on both binary trace cells give the exact spectral gap. -/
theorem binaryFourier_gap_of_cell_bounds {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (L : E →ₗ[ZMod 2] ZMod 2) (ρ : ℝ)
    (h₀ : ((X.filter (fun v => L (f v) = 0)).card : ℝ) / X.card ≤ ρ)
    (h₁ : ((X.filter (fun v => L (f v) ≠ 0)).card : ℝ) / X.card ≤ ρ) :
    |binaryFourier f X L| ≤ 2 * ρ - 1 := by
  have hxp : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hsum : ((X.filter (fun v => L (f v) = 0)).card : ℝ) +
      ((X.filter (fun v => L (f v) ≠ 0)).card : ℝ) = X.card := by
    exact_mod_cast X.card_filter_add_card_filter_not (fun v => L (f v) = 0)
  have hp : ((X.filter (fun v => L (f v) = 0)).card : ℝ) / X.card +
      ((X.filter (fun v => L (f v) ≠ 0)).card : ℝ) / X.card = 1 := by
    rw [← add_div, hsum, div_self hxp.ne']
  rw [binaryFourier_eq_mass_difference]
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- A nonzero binary linear form has two affine fibers of codimension one. -/
theorem affine_fiber_direction_finrank {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) (a : E) :
    1 + Module.finrank (ZMod 2) (AffineSubspace.mk' a L.ker).direction =
      Module.finrank (ZMod 2) E := by
  rw [AffineSubspace.direction_mk', add_comm]
  exact Module.Dual.finrank_ker_add_one_of_ne_zero hL


/-- The nontrivial-character bound stated after (2.2), for recentered labels
whose affine hull has full dimension. -/
theorem binaryFourier_gap_of_affine_maximizer {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (hfull : labelAffineDimension f X = Module.finrank (ZMod 2) E)
    (L : E →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    |binaryFourier f X L| ≤ 2 * Real.exp (-lam) - 1 := by
  have hcod (a : E) : 1 + Module.finrank (ZMod 2) (AffineSubspace.mk' a L.ker).direction ≤
      labelAffineDimension f X := by
    rw [affine_fiber_direction_finrank L hL a, hfull]
  have hzero := affine_restriction_mass_bound f lam hlam X hX hmax
    (AffineSubspace.mk' (0 : E) L.ker) 1 (hcod 0)
  obtain ⟨a, ha⟩ := LinearMap.surjective hL (1 : ZMod 2)
  have hone := affine_restriction_mass_bound f lam hlam X hX hmax
    (AffineSubspace.mk' a L.ker) 1 (hcod a)
  have hbits : ∀ z : ZMod 2, z ≠ 0 ↔ z = 1 := by decide
  apply binaryFourier_gap_of_cell_bounds f X hX L (Real.exp (-lam))
  · simpa [AffineSubspace.mem_mk', LinearMap.mem_ker] using hzero
  · have hfilter : X.filter (fun v => f v ∈ AffineSubspace.mk' a L.ker) =
        X.filter (fun v => L (f v) ≠ 0) := by
      apply Finset.filter_congr
      intro v _
      simp [AffineSubspace.mem_mk', LinearMap.mem_ker, map_sub, ha, hbits, sub_eq_zero]
    simpa only [hfilter, Nat.cast_one, mul_one] using hone


/-- A linear character on a recentered support subspace is bounded using affine
restrictions in the original ambient space. No full-dimensionality assumption
on that original ambient space is needed. -/
theorem binaryFourier_gap_on_recentered_subspace {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (U : Submodule (ZMod 2) E) (a : E) (u : V → U)
    (hu : ∀ v ∈ X, (u v : E) = f v - a)
    (hdim : labelAffineDimension f X = Module.finrank (ZMod 2) U)
    (L : U →ₗ[ZMod 2] ZMod 2) (hL : L ≠ 0) :
    |binaryFourier u X L| ≤ 2 * Real.exp (-lam) - 1 := by
  have hmap (w : U) : (w : E) ∈ L.ker.map U.subtype ↔ w ∈ L.ker := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, heq⟩
      have he : z = w := Subtype.ext heq
      exact he ▸ hz
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hcell (q : U) :
      ((X.filter (fun v => L (u v) = L q)).card : ℝ) / X.card ≤ Real.exp (-lam) := by
    let Q := AffineSubspace.mk' ((q : E) + a) (L.ker.map U.subtype)
    have hcod : 1 + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension f X := by
      have hdir : Q.direction = L.ker.map U.subtype := AffineSubspace.direction_mk' _ _
      have hdQ := congrArg (fun S : Submodule (ZMod 2) E => Module.finrank (ZMod 2) S) hdir
      have hdimQ : Module.finrank (ZMod 2) Q.direction = Module.finrank (ZMod 2) L.ker :=
        hdQ.trans (Submodule.finrank_map_subtype_eq U L.ker)
      rw [hdimQ, hdim, add_comm]
      exact (Module.Dual.finrank_ker_add_one_of_ne_zero hL).le
    have hm := affine_restriction_mass_bound f lam hlam X hX hmax Q 1 hcod
    have hf : X.filter (fun v => f v ∈ Q) = X.filter (fun v => L (u v) = L q) := by
      apply Finset.filter_congr
      intro v hv
      change f v - ((q : E) + a) ∈ L.ker.map U.subtype ↔ L (u v) = L q
      have hdiff : f v - ((q : E) + a) = ((u v - q : U) : E) := by
        simp only [Submodule.coe_sub, hu v hv]
        abel
      rw [hdiff, hmap, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simpa only [hf, Nat.cast_one, mul_one] using hm
  have hzero := hcell (0 : U)
  obtain ⟨q, hq⟩ := LinearMap.surjective hL (1 : ZMod 2)
  have hone := hcell q
  apply binaryFourier_gap_of_cell_bounds u X hX L (Real.exp (-lam))
  · simpa only [map_zero] using hzero
  · have hbits : ∀ z : ZMod 2, z = 1 ↔ z ≠ 0 := by decide
    simpa only [hq, hbits] using hone


/-- The spectral gap for the actual recentered law in §2.1, including a proper
affine hull and repeated labels. -/
theorem binaryFourier_gap_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (L : (affineSpan (ZMod 2) (f '' (X : Set V))).direction →ₗ[ZMod 2] ZMod 2)
    (hL : L ≠ 0) :
    |binaryFourier (recenteredLabels f X a ha) X L| ≤ 2 * Real.exp (-lam) - 1 := by
  apply binaryFourier_gap_on_recentered_subspace f lam hlam X hX hmax _ a
    (recenteredLabels f X a ha) ?_ rfl L hL
  intro v hv
  simp [recenteredLabels, hv]

end BinaryAdjacencyRank
