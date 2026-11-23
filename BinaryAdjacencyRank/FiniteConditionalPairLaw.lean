module
public import BinaryAdjacencyRank.TerminalCandidateLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Conditioning two independent packet copies on the same class has
exactly the square of that class's original mass. -/
theorem finite_class_pair_mass {Ω : Type*} (T : Finset Ω) (μ : Ω → ℝ) :
    (∑ xy ∈ T.product T, μ xy.1*μ xy.2) = (∑ x ∈ T, μ x)^2 := by
  rw [Finset.product_eq_sprod, Finset.sum_product]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

/-- The product of the two normalized terminal laws is the original
product law conditioned on the actual pair class. -/
theorem normalized_class_pair_law {Ω : Type*} [DecidableEq Ω]
    (T : Finset Ω) (μ : Ω → ℝ) (x y : Ω) :
    (if x ∈ T then μ x/(∑ a ∈ T, μ a) else 0)*(if y ∈ T then μ y/(∑ a ∈ T, μ a) else 0) =
      if (x,y) ∈ T.product T then
        μ x*μ y/(∑ ab ∈ T.product T, μ ab.1*μ ab.2) else 0 := by
  rw [finite_class_pair_mass]
  by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;>
    simp only [Finset.product_eq_sprod,Finset.mem_product,hx,hy,true_and,and_true,false_and,and_false,ite_true,ite_false,mul_zero,zero_mul]
  rw [div_mul_div_comm,pow_two]

/-- The two-candidate conditioning cost is twice the single-class
exponent, with no additional counting loss. -/
theorem finite_pair_class_exponential_mass {Ω : Type*}
    (T : Finset Ω) (μ : Ω → ℝ) (H : ℝ) (hT : Real.exp (-H) ≤ ∑ x ∈ T, μ x) :
    Real.exp (-2*H) ≤ ∑ xy ∈ T.product T, μ xy.1*μ xy.2 := by
  rw [finite_class_pair_mass]
  have he : Real.exp (-2*H) = Real.exp (-H)^2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hT 2
end BinaryAdjacencyRank
