module
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact expectation under the exposed pushforward of any finite law.
It applies to edge observables and their products in the reference law. -/
theorem finite_pushforward_expectation {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (f : Ω → Ξ) (g : Ξ → ℝ) :
    (∑ x, μ x*g (f x)) = ∑ y : Ξ, (∑ x, if f x=y then μ x else 0)*g y := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [ite_mul,zero_mul]
  simp

/-- Reindexing actual physical configurations preserves their conditional
uniform law and every observable when the defining zero-sum event is
transported exactly. No probability comparison cost is introduced. -/
theorem uniform_conditioned_equiv_expectation {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (P : Ω → Prop) (Q : Ξ → Prop) (hP : ∀ x, P x ↔ Q (e x))
    (g : Ξ → ℝ) :
    (∑ x : Ω, (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0)*g (e x)) =
      ∑ y : Ξ, (if Q y then 1/((Finset.univ.filter Q).card:ℝ) else 0)*g y := by
  classical
  have hcard : (Finset.univ.filter P).card=(Finset.univ.filter Q).card := by
    apply Finset.card_bij (fun x _ => e x)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hP x).mp (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,e.apply_symm_apply y⟩
      apply (hP (e.symm y)).mpr
      simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hy).2
  have hpoint (x : Ω) : (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0) =
      if Q (e x) then 1/((Finset.univ.filter Q).card:ℝ) else 0 := by
    by_cases hx : P x
    · rw [if_pos hx,if_pos ((hP x).mp hx),hcard]
    · rw [if_neg hx,if_neg (fun h => hx ((hP x).mpr h))]
  simp_rw [hpoint]
  exact e.sum_comp (fun y => (if Q y then 1/((Finset.univ.filter Q).card:ℝ) else 0)*g y)

/-- The actual exposed marginal can be computed after any equivalent
configuration decomposition as the exact completion count over total
valid configurations. -/
theorem uniform_conditioned_equiv_marginal {Ω A Y : Type*}
    [Fintype Ω] [Fintype A] [Fintype Y]
    (e : Ω ≃ A × Y) (P : Ω → Prop) (Q : (A × Y) → Prop) (hP : ∀ x, P x ↔ Q (e x)) (a : A) :
    (∑ x : Ω, if (e x).1=a then (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0) else 0) =
      ((Finset.univ.filter (fun y : Y => Q (a,y))).card:ℝ)/((Finset.univ.filter Q).card:ℝ) := by
  classical
  have hh := uniform_conditioned_equiv_expectation e P Q hP (fun p => if p.1=a then (1:ℝ) else 0)
  calc
    _ = ∑ p : A × Y, if p.1=a then (if Q p then 1/((Finset.univ.filter Q).card:ℝ) else 0) else 0 := by
      simpa only [mul_ite,mul_one,mul_zero] using hh
    _ = ∑ y : Y, if Q (a,y) then 1/((Finset.univ.filter Q).card:ℝ) else 0 := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      simp
    _ = _ := by
      rw [← Finset.sum_filter,Finset.sum_const]
      simp only [nsmul_eq_mul]
      ring
end BinaryAdjacencyRank
