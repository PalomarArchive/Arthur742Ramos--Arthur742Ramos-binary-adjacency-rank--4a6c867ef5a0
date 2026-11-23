module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Reweighting a finite law by an almost constant positive likelihood
gives an explicit pointwise density comparison with that law. -/
theorem finite_conditional_density_comparison {Ω : Type*} [Fintype Ω]
    (μ f : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (c ε : ℝ) (hc : 0 < c) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1 / 2)
    (hf : ∀ x, (1 - ε) * c ≤ f x ∧ f x ≤ (1 + ε) * c) :
    let Z := ∑ x, μ x * f x
    0 < Z ∧ (∑ x, μ x * f x / Z) = 1 ∧
      ∀ x, (1 - 4 * ε) * μ x ≤ μ x * f x / Z ∧
        μ x * f x / Z ≤ (1 + 4 * ε) * μ x := by
  let Z := ∑ x, μ x * f x
  have hZlo : (1 - ε) * c ≤ Z := by
    calc
      _ = (∑ x, μ x) * ((1 - ε) * c) := by rw [hmass, one_mul]
      _ = ∑ x, μ x * ((1 - ε) * c) := by rw [Finset.sum_mul]
      _ ≤ Z := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x).1 (hμ x))
  have hZhi : Z ≤ (1 + ε) * c := by
    calc
      _ ≤ ∑ x, μ x * ((1 + ε) * c) := Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (hμ x))
      _ = (∑ x, μ x) * ((1 + ε) * c) := by rw [Finset.sum_mul]
      _ = _ := by rw [hmass, one_mul]
  have hZ : 0 < Z := lt_of_lt_of_le (mul_pos (by linarith only [hεhalf]) hc) hZlo
  refine ⟨hZ, ?_, ?_⟩
  · rw [← Finset.sum_div]
    exact div_self hZ.ne'
  · intro x
    have hf₀ : 0 ≤ f x := le_trans (mul_nonneg (by linarith only [hεhalf]) hc.le) (hf x).1
    have hnum : 0 ≤ μ x * f x := mul_nonneg (hμ x) hf₀
    constructor
    · by_cases hsmall : 1 - 4 * ε ≤ 0
      · exact (mul_nonpos_of_nonpos_of_nonneg hsmall (hμ x)).trans (div_nonneg hnum hZ.le)
      · apply (le_div_iff₀ hZ).mpr
        have hz := mul_le_mul_of_nonneg_left hZhi
          (mul_nonneg (by linarith only [hsmall] : 0 ≤ 1 - 4 * ε) (hμ x))
        have hεprod : (1 - 4 * ε) * (1 + ε) ≤ 1 - ε := by nlinarith only [hε, sq_nonneg ε]
        have he := mul_le_mul_of_nonneg_right hεprod (mul_nonneg (hμ x) hc.le)
        have hlo := mul_le_mul_of_nonneg_left (hf x).1 (hμ x)
        nlinarith only [hz, he, hlo]
    · apply (div_le_iff₀ hZ).mpr
      have hz := mul_le_mul_of_nonneg_left hZlo
        (mul_nonneg (by positivity : 0 ≤ 1 + 4 * ε) (hμ x))
      have hεprod : 1 + ε ≤ (1 + 4 * ε) * (1 - ε) := by nlinarith only [mul_nonneg hε (sub_nonneg.mpr hεhalf)]
      have he := mul_le_mul_of_nonneg_right hεprod (mul_nonneg (hμ x) hc.le)
      have hhi := mul_le_mul_of_nonneg_left (hf x).2 (hμ x)
      nlinarith only [hz, he, hhi]

/-- A pointwise conditional density bound transfers every exceptional event,
without imposing a lower bound on that event's original probability. -/
theorem finite_event_mass_of_density_bound {Ω : Type*} [Fintype Ω]
    (μ ν : Ω → ℝ) (C : ℝ) (h : ∀ x, ν x ≤ C * μ x)
    (P : Ω → Prop) [DecidablePred P] :
    (∑ x, if P x then ν x else 0) ≤ C * ∑ x, if P x then μ x else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact h x
  · simp
end BinaryAdjacencyRank
