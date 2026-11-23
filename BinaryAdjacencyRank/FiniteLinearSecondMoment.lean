module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact second-moment expansion for a finite weighted linear sum. -/
theorem finite_linear_second_moment_identity {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (a : E → ℝ) (X : E → Ω → ℝ) :
    (∑ x, μ x*(∑ e, a e*X e x)^2) =
      ∑ e : E, ∑ f : E, a e*a f*(∑ x, μ x*X e x*X f x) := by
  calc
    _ = ∑ x, ∑ e : E, ∑ f : E, μ x*a e*X e x*a f*X f x := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      ring
    _ = ∑ e : E, ∑ f : E, ∑ x, μ x*a e*X e x*a f*X f x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun x _ => by ring)

/-- A sparse relation of possibly correlated summands and a uniform small
cross-moment bound elsewhere control the full second moment. Repeated or
reversed edge indicators can be included in the sparse relation. -/
theorem finite_linear_second_moment_sparse_bound {Ω E : Type*} [Fintype Ω] [Fintype E]
    (μ : Ω → ℝ) (a : E → ℝ) (X : E → Ω → ℝ)
    (R : E → E → Prop) [∀ e, DecidablePred (R e)] (L : ℕ)
    (hrow : ∀ e, (Finset.univ.filter (R e)).card ≤ L)
    (A D σ : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (hσ : 0 ≤ σ)
    (ha : ∀ e, |a e| ≤ A)
    (hglobal : ∀ e f, |∑ x, μ x*X e x*X f x| ≤ D)
    (hfar : ∀ e f, ¬R e f → |∑ x, μ x*X e x*X f x| ≤ σ) :
    (∑ x, μ x*(∑ e, a e*X e x)^2) ≤
      A^2*((Fintype.card E : ℝ)*L*D+(Fintype.card E : ℝ)^2*σ) := by
  have hp (e f : E) : a e*a f*(∑ x, μ x*X e x*X f x) ≤
      A^2*((if R e f then D else 0)+σ) := by
    have hab : |a e| * |a f| ≤ A^2 := by
      simpa only [pow_two] using mul_le_mul (ha e) (ha f) (abs_nonneg _) hA
    have hb : |∑ x, μ x*X e x*X f x| ≤ (if R e f then D else 0)+σ := by
      by_cases h : R e f
      · rw [if_pos h]
        linarith only [hglobal e f,hσ]
      · rw [if_neg h,zero_add]
        exact hfar e f h
    calc
      _ ≤ |a e*a f*(∑ x, μ x*X e x*X f x)| := le_abs_self _
      _ = (|a e| * |a f|)*|∑ x, μ x*X e x*X f x| := by rw [abs_mul,abs_mul]
      _ ≤ _ := mul_le_mul hab hb (abs_nonneg _) (sq_nonneg _)
  have hrowbound (e : E) : (∑ f : E, A^2*((if R e f then D else 0)+σ)) ≤
      A^2*((L : ℝ)*D+(Fintype.card E : ℝ)*σ) := by
    have he : (∑ f : E, if R e f then D else 0) = ((Finset.univ.filter (R e)).card : ℝ)*D := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    rw [← Finset.mul_sum,Finset.sum_add_distrib,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hL : ((Finset.univ.filter (R e)).card : ℝ) ≤ L := by exact_mod_cast hrow e
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := mul_le_mul_of_nonneg_right hL hD
    linarith only [hh]
  rw [finite_linear_second_moment_identity]
  calc
    _ ≤ ∑ e : E, ∑ f : E, A^2*((if R e f then D else 0)+σ) :=
      Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun f _ => hp e f))
    _ ≤ ∑ _e : E, A^2*((L : ℝ)*D+(Fintype.card E : ℝ)*σ) := Finset.sum_le_sum (fun e _ => hrowbound e)
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
end BinaryAdjacencyRank
