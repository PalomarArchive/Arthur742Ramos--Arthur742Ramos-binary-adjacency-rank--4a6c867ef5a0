module
public import BinaryAdjacencyRank.FiniteIndependentHoeffding
public import BinaryAdjacencyRank.FiniteTupleTargets
public import BinaryAdjacencyRank.FiniteConditionalDensity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent bounded observations concentrate around prescribed means
with the exact accumulated cost of their individual mean errors. -/
theorem independent_sum_tail_of_approximate_means {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
    (μ X : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ) :
    (∑ ω : I → Ω, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ∏ i, μ i (ω i) else 0) ≤ 2*Real.exp (-ε^2/(4*Fintype.card I)) := by
  classical
  let m : I → ℝ := fun i => ∑ x, μ i x * X i x
  let Z : I → Ω → ℝ := fun i x => X i x-m i
  have hm₀ (i : I) : 0 ≤ m i := Finset.sum_nonneg (fun x _ => mul_nonneg (hμ i x) (hX i x).1)
  have hm₁ (i : I) : m i ≤ 1 := by
    calc
      _ ≤ ∑ x, μ i x := Finset.sum_le_sum (fun x _ => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hX i x).2 (hμ i x))
      _ = _ := hmass i
  have hZmean (i : I) : (∑ x, μ i x * Z i x) = 0 := by
    dsimp only [Z]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,hmass,one_mul]
    exact sub_self _
  have hZbound (i : I) (x : Ω) : |Z i x| ≤ 1 := by
    dsimp only [Z]
    exact abs_le.mpr ⟨by linarith only [(hX i x).1,hm₁ i],by linarith only [(hX i x).2,hm₀ i]⟩
  have herr : |∑ i, (m i-a i)| ≤ (Fintype.card I : ℝ)*δ := by
    calc
      _ ≤ ∑ i, |m i-a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => hmean i)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have himp (ω : I → Ω)
      (h : ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|) :
      ε ≤ |∑ i, Z i (ω i)| := by
    have he : (∑ i, X i (ω i))-(∑ i, a i) = (∑ i, Z i (ω i))+(∑ i, (m i-a i)) := by
      dsimp only [Z]
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      ring
    rw [he] at h
    have hh := abs_add_le (∑ i, Z i (ω i)) (∑ i, (m i-a i))
    linarith only [h,hh,herr]
  have hmono := finite_weighted_event_mass_mono (fun ω : I → Ω => ∏ i, μ i (ω i))
    (fun ω => Finset.prod_nonneg (fun i _ => hμ i (ω i)))
    (fun ω => ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|)
    (fun ω => ε ≤ |∑ i, Z i (ω i)|) himp
  exact hmono.trans (finite_independent_bounded_sum_abs_tail μ Z hμ hmass hZmean hZbound ε hε)

/-- Any pointwise marginal density comparison transfers the prescribed-mean
concentration estimate with its exact multiplicative factor. -/
theorem density_sum_tail_of_approximate_means {I Ω : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω]
    (μ X : I → Ω → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ)
    (ν : (I → Ω) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i))) :
    (∑ ω : I → Ω, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ν ω else 0) ≤ C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  have hh := finite_event_mass_of_density_bound (fun ω : I → Ω => ∏ i, μ i (ω i)) ν C hdensity
    (fun ω => ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (independent_sum_tail_of_approximate_means μ X hμ hmass hX a δ ε hδ hε hmean) hC)
end BinaryAdjacencyRank
