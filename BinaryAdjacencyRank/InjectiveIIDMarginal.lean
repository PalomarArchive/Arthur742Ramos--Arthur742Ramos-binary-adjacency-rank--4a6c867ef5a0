module
public import BinaryAdjacencyRank.IndependentCoordinateEvents
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Distinct physical coordinates have exactly their independent marginal
law, proved by splitting off the complement of the embedding image. -/
theorem finite_iid_injective_marginal {I J A : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A]
    (p : J ↪ I) (μ : A → ℝ) (hmass : ∑ a, μ a = 1)
    (P : (J → A) → Prop) [DecidablePred P] :
    (∑ x : I → A, if P (fun j => x (p j)) then ∏ i, μ (x i) else 0) =
      ∑ y : J → A, if P y then ∏ j, μ (y j) else 0 := by
  classical
  let R := {i : I // i ∉ Set.range p}
  let e : J ⊕ R ≃ I :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range p))
  have he (j : J) : e (Sum.inl j) = p j := rfl
  let ew : ((J ⊕ R) → A) ≃ (I → A) := Equiv.arrowCongr e (Equiv.refl A)
  have hew (x : (J ⊕ R) → A) (l : J ⊕ R) : ew x (e l) = x l := by
    change x (e.symm (e l)) = x l
    rw [e.symm_apply_apply]
  have hprod (x : (J ⊕ R) → A) : (∏ i : I, μ (ew x i)) = ∏ l : J ⊕ R, μ (x l) := by
    have hh := Equiv.prod_comp e (fun i => μ (ew x i))
    simpa only [hew] using hh.symm
  rw [← ew.sum_comp (fun x : I → A => if P (fun j => x (p j)) then ∏ i, μ (x i) else 0)]
  have hpoint (x : (J ⊕ R) → A) :
      (if P (fun j => ew x (p j)) then ∏ i, μ (ew x i) else 0) =
      (if P (fun j => x (Sum.inl j)) then ∏ l, Sum.elim (fun _ : J => μ) (fun _ : R => μ) l (x l) else 0) := by
    have hp : (fun j => ew x (p j)) = (fun j => x (Sum.inl j)) := by
      funext j
      rw [← he, hew]
    rw [hp, hprod]
    congr 1
    apply Finset.prod_congr rfl
    intro l _
    cases l <;> rfl
  simp_rw [hpoint]
  rw [finite_product_split_event]
  change (∑ η : R → A, (∏ j, μ (η j)) *
    (∑ ω : J → A, if P ω then ∏ j, μ (ω j) else 0)) = _
  rw [← Finset.sum_mul]
  have hR : (∑ η : R → A, ∏ j, μ (η j)) = 1 := by
    rw [← Fintype.prod_sum]
    simp only [hmass, Finset.prod_const_one]
  rw [hR, one_mul]
set_option backward.isDefEq.respectTransparency false in
/-- Agreement on disjoint embedded coordinate pairs has its exact
independent collision probability, even when other coordinates are present. -/
theorem finite_iid_disjoint_pair_agreement {I J A : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
    (p : J × Bool ↪ I) (μ : A → ℝ) (hmass : ∑ a, μ a = 1) :
    (∑ x : I → A, if ∀ j, x (p (j,false)) = x (p (j,true)) then ∏ i, μ (x i) else 0) =
      (∑ a : A, μ a ^ 2) ^ Fintype.card J := by
  classical
  rw [finite_iid_injective_marginal p μ hmass
    (fun y : J × Bool → A => ∀ j, y (j,false) = y (j,true))]
  let e : ((J × Bool) → A) ≃ (J → A × A) :=
    { toFun := fun x j => (x (j,false), x (j,true))
      invFun := fun y jb => if jb.2 then (y jb.1).2 else (y jb.1).1
      left_inv := by
        intro x
        funext ⟨j,b⟩
        cases b <;> rfl
      right_inv := by intro y; rfl }
  have hprod (y : J → A × A) :
      (∏ jb : J × Bool, μ (e.symm y jb)) = ∏ j, μ (y j).1 * μ (y j).2 := by
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro j _
    change (∏ b : Bool, μ (if b then (y j).2 else (y j).1)) = _
    simp [Fintype.prod_bool, mul_comm]
  rw [← e.symm.sum_comp (fun y : J × Bool → A =>
    if ∀ j, y (j,false) = y (j,true) then ∏ jb, μ (y jb) else 0)]
  calc
    _ = ∑ y : J → A × A, if ∀ j, (y j).1 = (y j).2 then ∏ j, μ (y j).1 * μ (y j).2 else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      change (if ∀ j, (y j).1 = (y j).2 then ∏ jb, μ (e.symm y jb) else 0) = _
      rw [hprod]
    _ = _ := independent_pairs_agreement_mass μ
end BinaryAdjacencyRank
