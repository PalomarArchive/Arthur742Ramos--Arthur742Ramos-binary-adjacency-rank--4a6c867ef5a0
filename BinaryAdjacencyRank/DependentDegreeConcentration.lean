module
public import BinaryAdjacencyRank.ConditionalDegreeConcentration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank


/-- Exact normalization of a finite product law with varying marginals. -/
theorem finite_independent_mass_dependent {I : Type*} {Ω : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) :
    (∑ ω : ∀ i, Ω i, ∏ i, μ i (ω i)) = 1 := by
  rw [← Fintype.prod_sum (fun i (x : Ω i) => μ i x)]
  simp only [hmass, Finset.prod_const_one]

/-- Hoeffding MGF for independent centered bounded finite variables,
including nonidentical rounding probabilities at different coordinates. -/
theorem finite_independent_centered_exponential_sum_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)]
    (μ Z : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1) (t : ℝ) :
    (∑ ω : ∀ i, Ω i, (∏ i, μ i (ω i)) * Real.exp (t * (∑ i, Z i (ω i)))) ≤
      Real.exp (t ^ 2 * Fintype.card I / 2) := by
  have heq :
      (∑ ω : ∀ i, Ω i, (∏ i, μ i (ω i)) * Real.exp (t * (∑ i, Z i (ω i)))) =
      ∏ i : I, (∑ x : Ω i, μ i x * Real.exp (t * Z i x)) := by
    simp_rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i (x : Ω i) => μ i x * Real.exp (t * Z i x))]
  rw [heq]
  calc
    _ ≤ ∏ _i : I, Real.exp (t ^ 2 / 2) := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg (fun x _ => mul_nonneg (hμ i x) (Real.exp_pos _).le))
      (fun i _ => finite_centered_bounded_exponential_sum (μ i) (Z i) (hμ i) (hmass i) (hmean i) (hbound i) t)
    _ = _ := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      congr 1
      ring

/-- A simultaneous-rounding-ready physical Hoeffding tail, with an
explicit finite product weight and dimension-dependent variance scale. -/
theorem finite_independent_bounded_sum_abs_tail_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [∀ i, Fintype (Ω i)] [Nonempty I]
    (μ Z : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hmean : ∀ i, (∑ x, μ i x * Z i x) = 0) (hbound : ∀ i x, |Z i x| ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε) :
    (∑ ω : ∀ i, Ω i, if ε ≤ |∑ i, Z i (ω i)| then ∏ i, μ i (ω i) else 0) ≤
      2 * Real.exp (-ε ^ 2 / (4 * Fintype.card I)) := by
  let N : ℝ := Fintype.card I
  let ν : (∀ i, Ω i) → ℝ := fun ω => ∏ i, μ i (ω i)
  let X : (∀ i, Ω i) → ℝ := fun ω => (∑ i, Z i (ω i)) / Real.sqrt N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hroot : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hν : ∀ ω, 0 ≤ ν ω := fun ω => Finset.prod_nonneg (fun i _ => hμ i (ω i))
  have hmgf (t : ℝ) : (∑ ω : ∀ i, Ω i, ν ω * Real.exp (t * X ω)) ≤ Real.exp (t ^ 2) := by
    have heq (ω : ∀ i, Ω i) : t * X ω = (t / Real.sqrt N) * (∑ i, Z i (ω i)) := by dsimp [X]; ring
    simp_rw [heq]
    have hh := finite_independent_centered_exponential_sum_dependent μ Z hμ hmass hmean hbound (t / Real.sqrt N)
    have hscale : (t / Real.sqrt N) ^ 2 * N / 2 = t ^ 2 / 2 := by
      rw [div_pow, Real.sq_sqrt hN.le]
      field_simp
    have hexp : (t / Real.sqrt N) ^ 2 * N / 2 ≤ t ^ 2 := by rw [hscale]; nlinarith only [sq_nonneg t]
    exact hh.trans (Real.exp_le_exp.mpr hexp)
  have hh := finite_subgaussian_abs_tail ν X hν hmgf (ε / Real.sqrt N) (by positivity)
  have hcond (ω : ∀ i, Ω i) : ε / Real.sqrt N ≤ |X ω| ↔ ε ≤ |∑ i, Z i (ω i)| := by
    dsimp [X]
    rw [abs_div, abs_of_pos hroot]
    exact div_le_div_iff_of_pos_right hroot
  simp_rw [hcond] at hh
  have hexp : -(ε / Real.sqrt N) ^ 2 / 4 = -ε ^ 2 / (4 * N) := by
    rw [div_pow, Real.sq_sqrt hN.le]
    ring
  rw [hexp] at hh
  exact hh



/-- Independent bounded observations concentrate around prescribed means
with the exact accumulated cost of their individual mean errors. -/
theorem independent_sum_tail_of_approximate_means_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)]
    (μ X : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ) :
    (∑ ω : ∀ i, Ω i, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ∏ i, μ i (ω i) else 0) ≤ 2*Real.exp (-ε^2/(4*Fintype.card I)) := by
  classical
  let m : I → ℝ := fun i => ∑ x, μ i x * X i x
  let Z : ∀ i, Ω i → ℝ := fun i x => X i x-m i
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
  have hZbound (i : I) (x : Ω i) : |Z i x| ≤ 1 := by
    dsimp only [Z]
    exact abs_le.mpr ⟨by linarith only [(hX i x).1,hm₁ i],by linarith only [(hX i x).2,hm₀ i]⟩
  have herr : |∑ i, (m i-a i)| ≤ (Fintype.card I : ℝ)*δ := by
    calc
      _ ≤ ∑ i, |m i-a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : I, δ := Finset.sum_le_sum (fun i _ => hmean i)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have himp (ω : ∀ i, Ω i)
      (h : ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|) :
      ε ≤ |∑ i, Z i (ω i)| := by
    have he : (∑ i, X i (ω i))-(∑ i, a i) = (∑ i, Z i (ω i))+(∑ i, (m i-a i)) := by
      dsimp only [Z]
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      ring
    rw [he] at h
    have hh := abs_add_le (∑ i, Z i (ω i)) (∑ i, (m i-a i))
    linarith only [h,hh,herr]
  have hmono := finite_weighted_event_mass_mono (fun ω : ∀ i, Ω i => ∏ i, μ i (ω i))
    (fun ω => Finset.prod_nonneg (fun i _ => hμ i (ω i)))
    (fun ω => ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|)
    (fun ω => ε ≤ |∑ i, Z i (ω i)|) himp
  exact hmono.trans (finite_independent_bounded_sum_abs_tail_dependent μ Z hμ hmass hZmean hZbound ε hε)

/-- Any pointwise marginal density comparison transfers the prescribed-mean
concentration estimate with its exact multiplicative factor. -/
theorem density_sum_tail_of_approximate_means_dependent {I : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)]
    (μ X : ∀ i, Ω i → ℝ) (hμ : ∀ i x, 0 ≤ μ i x) (hmass : ∀ i, (∑ x, μ i x) = 1)
    (hX : ∀ i x, 0 ≤ X i x ∧ X i x ≤ 1) (a : I → ℝ) (δ ε : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hmean : ∀ i, |(∑ x, μ i x * X i x)-a i| ≤ δ)
    (ν : (∀ i, Ω i) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hdensity : ∀ ω, ν ω ≤ C*(∏ i, μ i (ω i))) :
    (∑ ω : ∀ i, Ω i, if ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|
      then ν ω else 0) ≤ C*(2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  have hh := finite_event_mass_of_density_bound (fun ω : ∀ i, Ω i => ∏ i, μ i (ω i)) ν C hdensity
    (fun ω => ε+(Fintype.card I : ℝ)*δ ≤ |(∑ i, X i (ω i))-(∑ i, a i)|)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (independent_sum_tail_of_approximate_means_dependent μ X hμ hmass hX a δ ε hδ hε hmean) hC)


/-- Conditioning on a center label makes its incident edges independent.
Outside the specified exceptional center set, approximate half-means give
the degree tail; an actual exposed marginal density transfers it to the
reference configuration with its exact multiplicative cost. -/
theorem conditional_center_degree_tail_dependent {I X : Type*} {Ω : I → Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [∀ i, Fintype (Ω i)] [Fintype X]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (μ : ∀ i, Ω i → ℝ) (hμ : ∀ i y, 0 ≤ μ i y) (hmass : ∀ i, (∑ y, μ i y) = 1)
    (edge : X → ∀ i, Ω i → ℝ) (hedge : ∀ x i y, 0 ≤ edge x i y ∧ edge x i y ≤ 1)
    (bad : X → Prop) [DecidablePred bad] (δ ε η C : ℝ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hbad : (∑ x : X, if bad x then μ₀ x else 0) ≤ η)
    (hmean : ∀ x, ¬bad x → ∀ i, |(∑ y, μ i y*edge x i y)-1/2| ≤ δ)
    (ν : (X × (∀ i, Ω i)) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i, μ i (xy.2 i))) :
    (∑ xy : X × (∀ i, Ω i), if ε+(Fintype.card I : ℝ)*δ ≤
      |(∑ i, edge xy.1 i (xy.2 i))-(Fintype.card I : ℝ)/2| then ν xy else 0) ≤
        C*(η+2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  classical
  let E : X → (∀ i, Ω i) → Prop := fun x ω => ε+(Fintype.card I : ℝ)*δ ≤
    |(∑ i, edge x i (ω i))-(Fintype.card I : ℝ)/2|
  let T := 2*Real.exp (-ε^2/(4*Fintype.card I))
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hproduct (ω : ∀ i, Ω i) : 0 ≤ ∏ i, μ i (ω i) := Finset.prod_nonneg (fun i _ => hμ i (ω i))
  have hprodMass : (∑ ω : ∀ i, Ω i, ∏ i, μ i (ω i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass,Finset.prod_const_one]
  have hpoint (x : X) : (∑ ω : ∀ i, Ω i, if E x ω then ∏ i, μ i (ω i) else 0) ≤
      (if bad x then 1 else 0)+T := by
    by_cases hx : bad x
    · rw [if_pos hx]
      have hh : (∑ ω : ∀ i, Ω i, if E x ω then ∏ i, μ i (ω i) else 0) ≤ 1 := by
        apply le_of_le_of_eq _ hprodMass
        apply Finset.sum_le_sum
        intro ω _
        split_ifs
        · exact le_rfl
        · exact hproduct ω
      linarith only [hh,hT]
    · rw [if_neg hx,zero_add]
      have hh := independent_sum_tail_of_approximate_means_dependent μ (edge x) hμ hmass (hedge x)
        (fun _ => (1/2 : ℝ)) δ ε hδ hε (hmean x hx)
      simpa only [E,T,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div] using hh
  have hraw : (∑ xy : X × (∀ i, Ω i), if E xy.1 xy.2 then μ₀ xy.1*∏ i, μ i (xy.2 i) else 0) ≤ η+T := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ x : X, μ₀ x*(∑ ω : ∀ i, Ω i, if E x ω then ∏ i, μ i (ω i) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ω _
        split_ifs <;> simp
      _ ≤ ∑ x : X, μ₀ x*((if bad x then 1 else 0)+T) :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hμ₀ x))
      _ = (∑ x : X, if bad x then μ₀ x else 0)+T := by
        simp only [mul_add,mul_ite,mul_one,mul_zero,Finset.sum_add_distrib]
        rw [← Finset.sum_mul,hmass₀,one_mul]
      _ ≤ _ := by linarith only [hbad]
  exact (finite_event_mass_of_density_bound (fun xy : X × (∀ i, Ω i) => μ₀ xy.1*∏ i, μ i (xy.2 i)) ν C
    hdensity (fun xy => E xy.1 xy.2)).trans (mul_le_mul_of_nonneg_left hraw hC)

end BinaryAdjacencyRank
