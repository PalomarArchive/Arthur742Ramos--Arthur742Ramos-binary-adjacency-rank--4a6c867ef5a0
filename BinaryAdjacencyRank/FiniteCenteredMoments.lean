module
public import BinaryAdjacencyRank.FiniteLinearSecondMoment
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The centered cross moment is exactly the covariance, with counting
normalization supplied by the probability mass function. -/
theorem finite_centered_cross_moment {Ω : Type*} [Fintype Ω]
    (μ f g : Ω → ℝ) (hmass : ∑ x, μ x = 1) :
    (∑ x, μ x*(f x-(∑ y, μ y*f y))*(g x-(∑ y, μ y*g y))) =
      (∑ x, μ x*f x*g x)-(∑ x, μ x*f x)*(∑ x, μ x*g x) := by
  let a := ∑ y, μ y*f y
  let b := ∑ y, μ y*g y
  have heq (x : Ω) : μ x*(f x-a)*(g x-b) =
      μ x*f x*g x-b*(μ x*f x)-a*(μ x*g x)+(a*b)*μ x := by ring
  change (∑ x, μ x*(f x-a)*(g x-b)) = (∑ x, μ x*f x*g x)-a*b
  simp_rw [heq,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hmass,mul_one]
  change (∑ x, μ x*f x*g x)-b*a-a*b+a*b = (∑ x, μ x*f x*g x)-a*b
  ring

/-- Unit-interval observations have all centered cross moments bounded
by one, including repeated or reversed edge indicators. -/
theorem finite_centered_unit_cross_bound {Ω : Type*} [Fintype Ω]
    (μ f g : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) :
    |∑ x, μ x*(f x-(∑ y, μ y*f y))*(g x-(∑ y, μ y*g y))| ≤ 1 := by
  have hmean (a : Ω → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) :
      0 ≤ (∑ x, μ x*a x) ∧ (∑ x, μ x*a x) ≤ 1 := by
    refine ⟨Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (ha x).1),?_⟩
    calc
      _ ≤ ∑ x, μ x := Finset.sum_le_sum (fun x _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (ha x).2 (hμ x))
      _ = 1 := hmass
  have ha (a : Ω → ℝ) (ha : ∀ x, 0 ≤ a x ∧ a x ≤ 1) (x : Ω) :
      |a x-(∑ y, μ y*a y)| ≤ 1 := by
    have hm := hmean a ha
    exact abs_le.mpr ⟨by linarith only [(ha x).1,hm.2],by linarith only [(ha x).2,hm.1]⟩
  calc
    _ ≤ ∑ x, |μ x*(f x-(∑ y, μ y*f y))*(g x-(∑ y, μ y*g y))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, μ x := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul,abs_mul,abs_of_nonneg (hμ x)]
      have hh := mul_le_mul (ha f hf x) (ha g hg x) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      have hm := mul_le_mul_of_nonneg_left hh (hμ x)
      nlinarith only [hm]
    _ = 1 := hmass

/-- A finite sum of unit-interval edge observations has the stated
variance bound even with a bounded number of repeated-edge correlations. -/
theorem finite_unit_sum_variance_sparse_bound {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (a : E → ℝ) (X : E → Ω → ℝ) (hX : ∀ e x, 0 ≤ X e x ∧ X e x ≤ 1)
    (R : E → E → Prop) [∀ e, DecidablePred (R e)] (L : ℕ)
    (hrow : ∀ e, (Finset.univ.filter (R e)).card ≤ L)
    (A σ : ℝ) (hA : 0 ≤ A) (hσ : 0 ≤ σ) (ha : ∀ e, |a e| ≤ A)
    (hcov : ∀ e f, ¬R e f →
      |(∑ x, μ x*X e x*X f x)-(∑ x, μ x*X e x)*(∑ x, μ x*X f x)| ≤ σ) :
    (∑ x, μ x*(∑ e, a e*(X e x-(∑ y, μ y*X e y)))^2) ≤
      A^2*((Fintype.card E : ℝ)*L+(Fintype.card E : ℝ)^2*σ) := by
  let Y : E → Ω → ℝ := fun e x => X e x-(∑ y, μ y*X e y)
  have hglobal (e f : E) : |∑ x, μ x*Y e x*Y f x| ≤ 1 :=
    finite_centered_unit_cross_bound μ (X e) (X f) hμ hmass (hX e) (hX f)
  have hfar (e f : E) (hef : ¬R e f) : |∑ x, μ x*Y e x*Y f x| ≤ σ := by
    dsimp only [Y]
    rw [finite_centered_cross_moment μ (X e) (X f) hmass]
    exact hcov e f hef
  simpa only [mul_one] using finite_linear_second_moment_sparse_bound μ a Y R L hrow A 1 σ hA
    (by norm_num) hσ ha hglobal hfar
end BinaryAdjacencyRank
