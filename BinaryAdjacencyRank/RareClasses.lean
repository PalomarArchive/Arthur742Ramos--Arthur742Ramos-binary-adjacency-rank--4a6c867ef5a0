module

public import BinaryAdjacencyRank.RareEventMoments

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Classes of weight below δ/|C| together have total weight at most δ.
This justifies discarding tiny packet record classes without assuming a
lower bound on any individual class. -/
theorem rare_class_mass_le {Ω C : Type*} [Fintype Ω] [Fintype C] [Nonempty C]
    (μ : Ω → ℝ) (c : Ω → C) (δ : ℝ) (hδ : 0 ≤ δ) :
    (∑ x : Ω, if (∑ y : Ω, if c y = c x then μ y else 0) < δ / Fintype.card C
      then μ x else 0) ≤ δ := by
  let mass := fun a : C => ∑ x : Ω, if c x = a then μ x else 0
  have hQ : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hδQ : 0 ≤ δ / (Fintype.card C : ℝ) := by positivity
  have hfiber (a : C) :
      (∑ x : Ω, if c x = a then (if mass (c x) < δ / Fintype.card C then μ x else 0) else 0) =
        if mass a < δ / Fintype.card C then mass a else 0 := by
    have hterm (x : Ω) :
        (if c x = a then (if mass (c x) < δ / Fintype.card C then μ x else 0) else 0) =
        (if mass a < δ / Fintype.card C then (if c x = a then μ x else 0) else 0) := by
      by_cases hc : c x = a
      · simp only [hc, ite_true]
      · simp only [if_neg hc]
        split_ifs <;> rfl
    calc
      _ = ∑ x : Ω, if mass a < δ / Fintype.card C then (if c x = a then μ x else 0) else 0 :=
        Finset.sum_congr rfl (fun x _ => hterm x)
      _ = _ := by split_ifs <;> simp only [ite_true, ite_false, Finset.sum_const_zero, mass]
  have hsum : (∑ x : Ω, if mass (c x) < δ / Fintype.card C then μ x else 0) =
      ∑ a : C, if mass a < δ / Fintype.card C then mass a else 0 := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset Ω) c
      (fun x => if mass (c x) < δ / Fintype.card C then μ x else 0)]
    apply Finset.sum_congr rfl
    intro a ha
    simpa only [← Finset.sum_filter] using hfiber a
  change (∑ x : Ω, if mass (c x) < δ / Fintype.card C then μ x else 0) ≤ δ
  rw [hsum]
  calc
    _ ≤ ∑ _a : C, δ / Fintype.card C := by
      apply Finset.sum_le_sum
      intro a ha
      split_ifs with h
      · exact h.le
      · exact hδQ
    _ = δ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp

end BinaryAdjacencyRank
