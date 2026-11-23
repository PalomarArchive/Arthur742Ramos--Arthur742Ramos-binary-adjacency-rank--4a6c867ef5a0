module
public import BinaryAdjacencyRank.FiniteProductConditioning
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact finite Fubini formula for arbitrary weighted observations after
freezing a block of independent physical positions. -/
theorem finite_product_split_observable {P Q Ω : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ) (F : ((P ⊕ Q) → Ω) → ℝ) :
    (∑ ω : (P ⊕ Q) → Ω, (∏ i : P ⊕ Q, Sum.elim μ ν i (ω i))*F ω) =
      ∑ η : Q → Ω, (∏ j, ν j (η j))*(∑ ω : P → Ω, (∏ i, μ i (ω i))*F (Sum.elim ω η)) := by
  classical
  let e := Equiv.sumArrowEquivProdArrow P Q Ω
  rw [← e.symm.sum_comp (fun ω : (P ⊕ Q) → Ω => (∏ i : P ⊕ Q, Sum.elim μ ν i (ω i))*F ω)]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  change (∏ i : P ⊕ Q, Sum.elim μ ν i (Sum.elim ω η i))*F (Sum.elim ω η) = _
  rw [Fintype.prod_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr]
  ring

/-- Every injectively exposed subcollection has its exact product marginal,
including different physical laws at different positions. -/
theorem finite_product_injective_observable {I J Ω : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Ω]
    (p : J ↪ I) (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) (F : (J → Ω) → ℝ) :
    (∑ x : I → Ω, (∏ i, μ i (x i))*F (fun j => x (p j))) =
      ∑ y : J → Ω, (∏ j, μ (p j) (y j))*F y := by
  classical
  let R := {i : I // i ∉ Set.range p}
  let e : J ⊕ R ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range p))
  have he (j : J) : e (Sum.inl j) = p j := rfl
  let ew : ((J ⊕ R) → Ω) ≃ (I → Ω) := Equiv.arrowCongr e (Equiv.refl Ω)
  have hew (x : (J ⊕ R) → Ω) (l : J ⊕ R) : ew x (e l) = x l := by
    change x (e.symm (e l)) = x l
    rw [e.symm_apply_apply]
  have hprod (x : (J ⊕ R) → Ω) : (∏ i : I, μ i (ew x i)) =
      ∏ l : J ⊕ R, Sum.elim (fun j => μ (p j)) (fun r : R => μ r.val) l (x l) := by
    rw [← e.prod_comp (fun i => μ i (ew x i))]
    apply Finset.prod_congr rfl
    intro l _
    rw [hew]
    cases l <;> rfl
  rw [← ew.sum_comp (fun x : I → Ω => (∏ i, μ i (x i))*F (fun j => x (p j)))]
  have hpoint (x : (J ⊕ R) → Ω) : (∏ i : I, μ i (ew x i))*F (fun j => ew x (p j)) =
      (∏ l : J ⊕ R, Sum.elim (fun j => μ (p j)) (fun r : R => μ r.val) l (x l))*F (fun j => x (Sum.inl j)) := by
    rw [hprod]
    congr 1
    apply congrArg F
    funext j
    rw [← he,hew]
  simp_rw [hpoint]
  rw [finite_product_split_observable]
  change (∑ η : R → Ω, (∏ j, μ j.val (η j))*(∑ ω : J → Ω, (∏ j, μ (p j) (ω j))*F ω)) = _
  rw [← Finset.sum_mul]
  have hR : (∑ η : R → Ω, ∏ j, μ j.val (η j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass,Finset.prod_const_one]
  rw [hR,one_mul]
end BinaryAdjacencyRank
