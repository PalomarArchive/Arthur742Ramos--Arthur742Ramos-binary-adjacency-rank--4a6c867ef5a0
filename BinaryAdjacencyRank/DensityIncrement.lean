module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.Foundations
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

public section
open scoped Classical
namespace BinaryAdjacencyRank

/-- The affine-potential selection argument does not depend on how dimension
is computed. This lemma supplies its finite maximizer, with an arbitrary
natural-valued dimension function and nonnegative penalty. -/
theorem exists_potential_maximizer {V : Type*} [Fintype V] [Nonempty V]
    (dim : Finset V → ℕ) (lam : ℝ) :
    ∃ X : Finset V, X.Nonempty ∧ ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * dim Y ≤ Real.log (X.card : ℝ) - lam * dim X := by
  classical
  let candidates : Finset (Finset V) := Finset.univ.powerset.filter Finset.Nonempty
  have hc : candidates.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨{v}, Finset.mem_filter.mpr ⟨?_, by simp⟩⟩
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  obtain ⟨X, hX, hmax⟩ := candidates.exists_max_image
    (fun Y => Real.log (Y.card : ℝ) - lam * dim Y) hc
  refine ⟨X, (Finset.mem_filter.mp hX).2, fun Y hY => ?_⟩
  exact hmax Y (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hY⟩)

/-- The maximizing set retains the large cardinality required in §2.1. -/
theorem potential_maximizer_log_card_lower {V : Type*} [Fintype V] [Nonempty V]
    (dim : Finset V → ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (d : ℕ)
    (hbound : dim Finset.univ ≤ d) (X : Finset V)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * dim Y ≤ Real.log (X.card : ℝ) - lam * dim X) :
    Real.log (Fintype.card V : ℝ) - lam * d ≤ Real.log (X.card : ℝ) := by
  have hh := hmax Finset.univ Finset.univ_nonempty
  simp only [Finset.card_univ] at hh
  have hb : (dim Finset.univ : ℝ) ≤ d := by exact_mod_cast hbound
  have hx : (0 : ℝ) ≤ dim X := Nat.cast_nonneg _
  nlinarith

/-- Every nonempty subset pays the exact dimension loss in the potential.
For an affine restriction of codimension j this yields exp(-lam*j). -/
theorem potential_maximizer_density_bound {V : Type*} [Fintype V]
    (dim : Finset V → ℕ) (lam : ℝ) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * dim Y ≤ Real.log (X.card : ℝ) - lam * dim X)
    (Y : Finset V) :
    (Y.card : ℝ) / X.card ≤ Real.exp (-lam * ((dim X : ℝ) - dim Y)) := by
  by_cases hY : Y.Nonempty
  · have hxp : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    have hyp : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
    have hm := hmax Y hY
    have hlog : Real.log ((Y.card : ℝ) / X.card) ≤ -lam * ((dim X : ℝ) - dim Y) := by
      rw [Real.log_div (ne_of_gt hyp) (ne_of_gt hxp)]
      linarith
    simpa only [Real.exp_log (div_pos hyp hxp)] using Real.exp_le_exp.mpr hlog
  · have hy0 : Y.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hY)
    simp [hy0, (Real.exp_pos _).le]

/-- Saturation: adjoining vertices without increasing dimension cannot enlarge
a maximizing set. Applied to an affine hull, every vertex above that hull is
therefore retained, with its multiplicity as a physical vertex. -/
theorem potential_maximizer_saturated {V : Type*} [Fintype V]
    (dim : Finset V → ℕ) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * dim Y ≤ Real.log (X.card : ℝ) - lam * dim X)
    (Y : Finset V) (hXY : X ⊆ Y) (hdim : dim Y ≤ dim X) : Y = X := by
  have hY : Y.Nonempty := hX.mono hXY
  have hxp : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hyp : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have hm := hmax Y hY
  have hd : (dim Y : ℝ) ≤ dim X := by exact_mod_cast hdim
  have hlog : Real.log (Y.card : ℝ) ≤ Real.log (X.card : ℝ) := by nlinarith
  have hcard : Y.card ≤ X.card := by
    exact_mod_cast (Real.log_le_log_iff hyp hxp).mp hlog
  exact Finset.eq_of_subset_of_card_le hXY hcard |>.symm

/-- The dimension penalty is bounded by the ambient binary dimension. -/
theorem labelAffineDimension_le {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) :
    labelAffineDimension f X ≤ Module.finrank (ZMod 2) E := by
  exact Submodule.finrank_le _

/-- Section 2.1's maximizing set, with its actual affine dimension and complete
saturation above its label hull. Every physical vertex above the hull is kept. -/
theorem exists_saturated_affine_maximizer {V E : Type*} [Fintype V] [Nonempty V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ X : Finset V, X.Nonempty ∧
      (∀ Y : Finset V, Y.Nonempty →
        Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
          Real.log (X.card : ℝ) - lam * labelAffineDimension f X) ∧
      (∀ v : V, f v ∈ affineSpan (ZMod 2) (f '' (X : Set V)) ↔ v ∈ X) ∧
      Real.log (Fintype.card V : ℝ) - lam * Module.finrank (ZMod 2) E ≤
        Real.log (X.card : ℝ) := by
  obtain ⟨X, hX, hmax⟩ := exists_potential_maximizer (labelAffineDimension f) lam
  refine ⟨X, hX, hmax, ?_, ?_⟩
  · let Y := Finset.univ.filter (fun v => f v ∈ affineSpan (ZMod 2) (f '' (X : Set V)))
    have hXY : X ⊆ Y := by
      intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        subset_affineSpan (ZMod 2) _ ⟨v, hv, rfl⟩⟩
    have hspan : affineSpan (ZMod 2) (f '' (Y : Set V)) =
        affineSpan (ZMod 2) (f '' (X : Set V)) := by
      apply le_antisymm
      · apply affineSpan_le.mpr
        rintro z ⟨v, hv, rfl⟩
        exact (Finset.mem_filter.mp hv).2
      · exact affineSpan_mono (ZMod 2) (Set.image_mono hXY)
    have hdim : labelAffineDimension f Y ≤ labelAffineDimension f X := by
      exact le_of_eq (congrArg (fun S : AffineSubspace (ZMod 2) E =>
        Module.finrank (ZMod 2) S.direction) hspan)
    have heq := potential_maximizer_saturated (labelAffineDimension f) lam hlam X hX hmax Y hXY hdim
    intro v
    have hmem : v ∈ Y ↔ f v ∈ affineSpan (ZMod 2) (f '' (X : Set V)) := by simp [Y]
    rw [heq] at hmem
    exact hmem.symm
  · exact potential_maximizer_log_card_lower (labelAffineDimension f) lam hlam _
      (labelAffineDimension_le f _) X hmax

/-- Equation (2.2), expressed as the proportion of physical vertices in a
restricted affine subspace. Repeated label values retain their multiplicities. -/
theorem affine_restriction_mass_bound {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam) (X : Finset V) (hX : X.Nonempty)
    (hmax : ∀ Y : Finset V, Y.Nonempty →
      Real.log (Y.card : ℝ) - lam * labelAffineDimension f Y ≤
        Real.log (X.card : ℝ) - lam * labelAffineDimension f X)
    (Q : AffineSubspace (ZMod 2) E) (j : ℕ)
    (hcod : j + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension f X) :
    ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j) := by
  let Y := X.filter (fun v => f v ∈ Q)
  have hs : affineSpan (ZMod 2) (f '' (Y : Set V)) ≤ Q := by
    apply affineSpan_le.mpr
    rintro z ⟨v, hv, rfl⟩
    exact (Finset.mem_filter.mp hv).2
  have hdim : labelAffineDimension f Y ≤ Module.finrank (ZMod 2) Q.direction :=
    Submodule.finrank_mono (AffineSubspace.direction_le hs)
  have hdimR : (labelAffineDimension f Y : ℝ) ≤ Module.finrank (ZMod 2) Q.direction := by
    exact_mod_cast hdim
  have hcodR : (j : ℝ) + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension f X := by
    exact_mod_cast hcod
  apply (potential_maximizer_density_bound (labelAffineDimension f) lam X hX hmax Y).trans
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The large saturated set of §2.1 and its affine anticoncentration estimate,
with explicit finite hypotheses instead of an implicit sufficiently-large regime. -/
theorem exists_large_affine_restriction {V E : Type*} [Fintype V] [Nonempty V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (lam : ℝ) (hlam : 0 ≤ lam)
    (hpenalty : lam * Module.finrank (ZMod 2) E ≤ Real.log (Fintype.card V : ℝ) / 10) :
    ∃ X : Finset V, X.Nonempty ∧
      Real.exp ((9 / 10 : ℝ) * Real.log (Fintype.card V : ℝ)) ≤ (X.card : ℝ) ∧
      (∀ v : V, f v ∈ affineSpan (ZMod 2) (f '' (X : Set V)) ↔ v ∈ X) ∧
      (∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
        j + Module.finrank (ZMod 2) Q.direction ≤ labelAffineDimension f X →
        ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j)) := by
  obtain ⟨X, hX, hmax, hsat, hsize⟩ := exists_saturated_affine_maximizer f lam hlam
  refine ⟨X, hX, ?_, hsat, ?_⟩
  · have hx : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
    rw [← Real.exp_log hx]
    apply Real.exp_le_exp.mpr
    linarith
  · intro Q j hj
    exact affine_restriction_mass_bound f lam hlam X hX hmax Q j hj

end BinaryAdjacencyRank
