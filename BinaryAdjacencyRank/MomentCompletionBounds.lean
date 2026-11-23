module
public import BinaryAdjacencyRank.FiniteSumMixing
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Completion probabilities from the moment-and-gap mixing estimate
are uniform over every target, without a full dual-cardinality gap loss. -/
theorem uniform_moment_completion_probability_bounds {I J E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (v : E) :
    (1-ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) ≤
      ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ)/Fintype.card (∀ i, X i) ∧
    ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ)/Fintype.card (∀ i, X i) ≤
      (1+ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) := by
  have hh := (uniform_sum_mixing_of_moments f E₀ g hmoment hgap v).trans hmix
  rw [mul_div_assoc] at hh
  have hlo := (abs_le.mp hh).1
  have hhi := (abs_le.mp hh).2
  have hc : (0:ℝ) < Fintype.card (Module.Dual (ZMod 2) E) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (div_le_iff₀ hc).mpr
    nlinarith only [hlo]
  · apply (le_div_iff₀ hc).mpr
    nlinarith only [hhi]

/-- The actual moment-and-gap hypothesis gives positive mass to every
completion target once its error is below one. -/
theorem uniform_moment_sum_fibre_nonempty {I J E : Type*}
    [Fintype I] [Nonempty I] [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (hε : ε < 1) (v : E) :
    (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty := by
  have hlo := (uniform_moment_completion_probability_bounds f E₀ g ε hmoment hgap hmix v).1
  have hpos : 0 < (1-ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) := by positivity
  have hp := hpos.trans_le hlo
  have hcardpos : (0:ℝ) < (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card :=
    (div_pos_iff.mp hp).resolve_right (by intro h; exact (Nat.cast_nonneg _).not_gt h.1) |>.1
  exact Finset.card_pos.mp (by exact_mod_cast hcardpos)
end BinaryAdjacencyRank
