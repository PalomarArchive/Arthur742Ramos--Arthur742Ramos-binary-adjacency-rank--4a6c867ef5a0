module

public import BinaryAdjacencyRank.CountingFourier

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact weighted Fourier numerator for independent rows conditioned on
their label sum. This is the algebraic numerator in equation (3.2). -/
theorem conditional_sum_fourier_numerator {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → E) (T : I → Module.Dual (ZMod 2) E) (v : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ x : (∀ i, A i), if (∑ i, f i (x i)) = v then ∏ i, binarySign (T i (f i (x i))) else 0) =
      ∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ∑ x : A i, binarySign ((L + T i) (f i x)) := by
  let w := fun x : (∀ i, A i) => ∏ i, binarySign (T i (f i (x i)))
  have hterm (L : Module.Dual (ZMod 2) E) (x : ∀ i, A i) :
      w x * binarySign (L ((∑ i, f i (x i)) - v)) =
        binarySign (L v) * ∏ i, binarySign ((L + T i) (f i (x i))) := by
    dsimp [w]
    simp only [ZModModule.sub_eq_add, map_add, binarySign_add, map_sum,
      binarySign_sum, LinearMap.add_apply, Finset.prod_mul_distrib]
    ring
  calc
    _ = ∑ x : (∀ i, A i), w x * (if (∑ i, f i (x i)) = v then
        (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      split_ifs <;> simp only [mul_zero, w] <;> ring
    _ = ∑ x : (∀ i, A i), w x * ∑ L : Module.Dual (ZMod 2) E,
        binarySign (L ((∑ i, f i (x i)) - v)) := by
      simp only [sum_binarySign_dual, sub_eq_zero]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L hL
      rw [Fintype.prod_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => hterm L x)

/-- The exact conditional Fourier quotient for a feasible label sum,
including its probability denominator. This is equation (3.2) for arbitrary
independent finite physical sample spaces, allowing repeated labels. -/
theorem conditional_sum_fourier_quotient {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (T : I → Module.Dual (ZMod 2) E) (v : E)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).Nonempty) :
    (∑ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
        ∏ i, binarySign (T i (f i (x i)))) /
      (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card =
      (∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign ((L + T i) (f i x))) / Fintype.card (A i))) /
      ((Fintype.card E : ℝ) *
        (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card /
          Fintype.card (∀ i, A i)) := by
  let F := Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)
  let q := (Fintype.card E : ℝ)
  let n := (Fintype.card (∀ i, A i) : ℝ)
  let c := (F.card : ℝ)
  let w := fun x : (∀ i, A i) => ∏ i, binarySign (T i (f i (x i)))
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast Fintype.card_ne_zero
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast Fintype.card_ne_zero
  have hc : c ≠ 0 := by dsimp [c]; exact_mod_cast hfeasible.card_ne_zero
  have hraw := conditional_sum_fourier_numerator f T v
  rw [binary_dual_card, ← Finset.sum_filter] at hraw
  have hnorm : (∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
      ∏ i, ((∑ x : A i, binarySign ((L + T i) (f i x))) / Fintype.card (A i))) =
      ((∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ∑ x : A i, binarySign ((L + T i) (f i x))) / n) := by
    simp_rw [Finset.prod_div_distrib]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro L hL
    rw [← mul_div_assoc]
    congr 1
    simp only [n, Fintype.card_pi, Nat.cast_prod]
  rw [hnorm, ← hraw]
  change (∑ x ∈ F, w x) / c = ((q * ∑ x ∈ F, w x) / n) / (q * c / n)
  field_simp

end BinaryAdjacencyRank
