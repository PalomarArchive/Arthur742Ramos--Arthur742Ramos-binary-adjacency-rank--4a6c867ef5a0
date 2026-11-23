module

public import BinaryAdjacencyRank.DensityIncrement
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Cardinality

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A constant evaluation rectangle lies over the annihilator of the span of
its row differences. This records both its exact codimension and the number
of possible rows, without any injectivity assumption on physical labels. -/
theorem rectangle_annihilator {E V : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (A : Finset (Module.Dual (ZMod 2) E)) (hA : A.Nonempty)
    (f : V → E) (I : Finset V) (c : ZMod 2)
    (hrect : ∀ L ∈ A, ∀ v ∈ I, L (f v) = c) :
    ∃ (j : ℕ) (Q : AffineSubspace (ZMod 2) E),
      j + Module.finrank (ZMod 2) Q.direction = Module.finrank (ZMod 2) E ∧
      A.card ≤ 2 ^ j ∧ ∀ v ∈ I, f v ∈ Q := by
  obtain ⟨L₀, hL₀⟩ := hA
  let D := Submodule.span (ZMod 2) ((A.image (fun L => L - L₀)) : Set (Module.Dual (ZMod 2) E))
  let Q := D.dualCoannihilator.toAffineSubspace
  have hdiff (L : Module.Dual (ZMod 2) E) (hL : L ∈ A) : L - L₀ ∈ D :=
    Submodule.subset_span (Finset.mem_image.mpr ⟨L, hL, rfl⟩)
  let g : {L // L ∈ A} → D := fun L => ⟨L.val - L₀, hdiff L.val L.property⟩
  have hg : Function.Injective g := by
    intro L M h
    apply Subtype.ext
    have he : L.val - L₀ = M.val - L₀ := congrArg Subtype.val h
    simpa only [sub_add_cancel] using congrArg (fun z => z + L₀) he
  let : Finite D := Module.finite_of_finite (ZMod 2)
  have hcard : A.card ≤ Nat.card D := by
    have hh := Nat.card_le_card_of_injective g hg
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hh
  have hDcard : Nat.card D = 2 ^ Module.finrank (ZMod 2) D := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  refine ⟨Module.finrank (ZMod 2) D, Q, ?_, hcard.trans_eq hDcard, ?_⟩
  · have hdir : Q.direction = D.dualCoannihilator := Submodule.toAffineSubspace_direction _
    rw [hdir]
    exact Subspace.finrank_add_finrank_dualCoannihilator_eq D
  · intro v hv
    change f v ∈ D.dualCoannihilator
    rw [Submodule.mem_dualCoannihilator]
    have hDker : D ≤ (Module.Dual.eval (ZMod 2) E (f v)).ker := by
      apply Submodule.span_le.mpr
      intro L hL
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hL
      change (M - L₀) (f v) = 0
      simp only [LinearMap.sub_apply, hrect M hM v hv, hrect L₀ hL₀ v hv, sub_self]
    intro L hL
    exact hDker hL

/-- Affine anticoncentration obstructs a large constant rectangle. The row
and physical-column fractions force a common integer codimension j with
p|A|≤2^j and q≤exp(-λj). This is the finite geometric step behind (2.4). -/
theorem rectangle_obstruction_of_affine_mass {E V : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (lam : ℝ)
    (hmass : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((X.filter (fun v => f v ∈ Q)).card : ℝ) / X.card ≤ Real.exp (-lam * j))
    (A T : Finset (Module.Dual (ZMod 2) E)) (hT : T.Nonempty)
    (I : Finset V) (hIX : I ⊆ X) (p q : ℝ)
    (hrow : p * A.card ≤ (T.card : ℝ)) (hcol : q * X.card ≤ (I.card : ℝ))
    (c : ZMod 2) (hrect : ∀ L ∈ T, ∀ v ∈ I, L (f v) = c) :
    ∃ j : ℕ, j ≤ Module.finrank (ZMod 2) E ∧
      p * A.card ≤ (2 : ℝ) ^ j ∧ q ≤ Real.exp (-lam * j) := by
  obtain ⟨j, Q, hcod, hcard, hmem⟩ := rectangle_annihilator T hT f I c hrect
  have hsub : I ⊆ X.filter (fun v => f v ∈ Q) := fun v hv =>
    Finset.mem_filter.mpr ⟨hIX hv, hmem v hv⟩
  have hcardR : (T.card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hcard
  have hcolR : (I.card : ℝ) ≤ (X.filter (fun v => f v ∈ Q)).card := by
    exact_mod_cast Finset.card_le_card hsub
  have hXpos : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  refine ⟨j, by omega, hrow.trans hcardR, ?_⟩
  exact ((le_div_iff₀ hXpos).mpr (hcol.trans hcolR)).trans (hmass Q j hcod.le)

end BinaryAdjacencyRank
