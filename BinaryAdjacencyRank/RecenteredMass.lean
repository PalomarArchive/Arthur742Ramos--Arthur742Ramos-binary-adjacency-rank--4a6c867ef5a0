module

public import BinaryAdjacencyRank.FourierDefinitions

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Affine anticoncentration is preserved when the physical labels are
translated into a support subspace. Subspaces of the original ambient space
may have larger codimension than the support; only the support dimension
appears in the hypothesis. -/
theorem affine_mass_on_recentered_subspace {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (lam : ℝ)
    (U : Submodule (ZMod 2) E) (a : E) (u : V → U)
    (hu : ∀ v ∈ X, (u v : E) = f v - a)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (Q : AffineSubspace (ZMod 2) U) (j : ℕ)
    (hcod : j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) U) :
    ((X.filter (fun v => u v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j) := by
  by_cases hQ : (Q : Set U).Nonempty
  · obtain ⟨q, hq⟩ := hQ
    let P := AffineSubspace.mk' ((q : E) + a) (Q.direction.map U.subtype)
    have hmap (w : U) : (w : E) ∈ Q.direction.map U.subtype ↔ w ∈ Q.direction := by
      rw [Submodule.mem_map]
      constructor
      · rintro ⟨z, hz, heq⟩
        exact (Subtype.ext heq : z = w) ▸ hz
      · intro hw
        exact ⟨w, hw, rfl⟩
    have hdim : Module.finrank (ZMod 2) P.direction = Module.finrank (ZMod 2) Q.direction := by
      have hdir : P.direction = Q.direction.map U.subtype := AffineSubspace.direction_mk' _ _
      rw [hdir]
      exact Submodule.finrank_map_subtype_eq U Q.direction
    have hf : X.filter (fun v => f v ∈ P) = X.filter (fun v => u v ∈ Q) := by
      apply Finset.filter_congr
      intro v hv
      change f v - ((q : E) + a) ∈ Q.direction.map U.subtype ↔ u v ∈ Q
      have hdiff : f v - ((q : E) + a) = ((u v - q : U) : E) := by
        simp only [Submodule.coe_sub, hu v hv]
        abel
      rw [hdiff, hmap]
      have hmem := Q.vadd_mem_iff_mem_direction (u v - q) hq
      simpa only [vadd_eq_add, sub_add_cancel] using hmem.symm
    have hp := hmass P j (by rw [hdim]; exact hcod)
    simpa only [hf] using hp
  · have hfilter : X.filter (fun v => u v ∈ Q) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hQ ⟨u v, (Finset.mem_filter.mp hv).2⟩
    simp only [hfilter, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- Full affine mass bound for the concrete recentered law of a potential
maximizer, including proper support hulls and repeated physical labels. -/
theorem affine_mass_recentered {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (a : E) (ha : a ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    (Q : AffineSubspace (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction)
    (j : ℕ) (hcod : j + Module.finrank (ZMod 2) Q.direction ≤
      Module.finrank (ZMod 2) (affineSpan (ZMod 2) (f '' (X : Set V))).direction) :
    ((X.filter (fun v => recenteredLabels f X a ha v ∈ Q)).card : ℝ) / X.card ≤
      Real.exp (-lam * j) := by
  apply affine_mass_on_recentered_subspace f X lam _ a (recenteredLabels f X a ha)
  · intro v hv
    simp [recenteredLabels, hv]
  · intro P k hk
    exact affine_restriction_mass_bound f lam hlam X hX hmax P k hk
  · exact hcod

end BinaryAdjacencyRank
