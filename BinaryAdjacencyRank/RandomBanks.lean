module

public import BinaryAdjacencyRank.BankConcentration

public section
open scoped Classical BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory
namespace BinaryAdjacencyRank

/-- Independent uniform assignment of physical positions gives simultaneous
raw-sum balance for a finite family of bounded tests. The explicit union
budget includes every bank and every test. No labels are deduplicated. -/
theorem exists_balanced_bank_assignment {V C K : Type*} [Fintype V] [Fintype C]
    [Nonempty C] [Fintype K] (X : Finset V) (F : K → V → ℝ)
    (hF : ∀ k, ∀ v ∈ X, |F k v| ≤ 1) (τ : ℝ) (hτ : 0 ≤ τ)
    (hbudget : 2 * (Fintype.card C : ℝ) * Fintype.card K *
      Real.exp (-τ ^ 2 / (2 * X.card)) < 1) :
    ∃ a : V → C, ∀ (i : C) (k : K),
      |(∑ v ∈ X, if a v = i then F k v else 0) -
        (∑ v ∈ X, F k v) / (Fintype.card C : ℝ)| < τ := by
  letI : MeasurableSpace C := ⊤
  letI : MeasurableSingletonClass C := ⟨fun _ => by trivial⟩
  let ν := (PMF.uniformOfFintype C).toMeasure
  letI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let μ : Measure (V → C) := Measure.pi (fun _ : V => ν)
  letI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hmean (i : C) (k : K) (v : V) :
      (∫ a : V → C, (if a v = i then F k v else 0) ∂μ) = F k v / (Fintype.card C : ℝ) := by
    change (∫ a : V → C, (fun c : C => if c = i then F k v else 0) (a v)
      ∂Measure.pi (fun _ : V => ν)) = _
    rw [integral_comp_eval (ι := V) (X := fun _ => C) (μ := fun _ : V => ν) (i := v)
      (f := fun c : C => if c = i then F k v else 0)
      (measurable_of_countable _).aestronglyMeasurable]
    dsimp [ν]
    rw [PMF.integral_eq_sum]
    simp [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_ite, smul_eq_mul, Finset.sum_ite_eq', div_eq_mul_inv, mul_comm]
  have hindep (i : C) (k : K) :
      iIndepFun (fun v (a : V → C) => if a v = i then F k v else 0) μ :=
    iIndepFun_pi (μ := fun _ : V => ν)
      (X := fun v (c : C) => if c = i then F k v else 0)
      (fun _ => (measurable_of_countable _).aemeasurable)
  have htail (i : C) (k : K) :
      μ.real {a : V → C | τ ≤ |(∑ v ∈ X, if a v = i then F k v else 0) -
        (∑ v ∈ X, F k v) / (Fintype.card C : ℝ)|} ≤
        2 * Real.exp (-τ ^ 2 / (2 * X.card)) := by
    have hb (v : V) (hv : v ∈ X) :
        ∀ᵐ a : V → C ∂μ, (if a v = i then F k v else 0) ∈ Set.Icc (-1 : ℝ) 1 := by
      apply ae_of_all
      intro a
      split_ifs
      · exact abs_le.mp (hF k v hv)
      · norm_num
    have hm (v : V) (_ : v ∈ X) :
        AEMeasurable (fun a : V → C => if a v = i then F k v else 0) μ :=
      ((measurable_of_countable (fun c : C => if c = i then F k v else 0)).comp
        (measurable_pi_apply v)).aemeasurable
    have hh := independent_bounded_sum_abs_tail μ
      (fun v (a : V → C) => if a v = i then F k v else 0) X (hindep i k) hb hm τ hτ
    simpa only [hmean, ← Finset.sum_div] using hh
  let bad := fun ik : C × K => {a : V → C | τ ≤
    |(∑ v ∈ X, if a v = ik.1 then F ik.2 v else 0) -
      (∑ v ∈ X, F ik.2 v) / (Fintype.card C : ℝ)|}
  obtain ⟨a, ha⟩ := exists_simultaneous_good μ bad
    (fun _ => 2 * Real.exp (-τ ^ 2 / (2 * X.card)))
    (fun ik => htail ik.1 ik.2) (by
      calc
        _ = 2 * (Fintype.card C : ℝ) * Fintype.card K *
            Real.exp (-τ ^ 2 / (2 * X.card)) := by simp [Fintype.card_prod]; ring
        _ < 1 := hbudget)
  exact ⟨a, fun i k => lt_of_not_ge (ha (i, k))⟩

end BinaryAdjacencyRank
