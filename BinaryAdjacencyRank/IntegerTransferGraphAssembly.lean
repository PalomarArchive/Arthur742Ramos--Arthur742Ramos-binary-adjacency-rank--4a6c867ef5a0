module
public import BinaryAdjacencyRank.ReserveAmalgamation
public import BinaryAdjacencyRank.IndependentReserveSelection
public import BinaryAdjacencyRank.BinaryPanelTotals
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- All capacity copies of every transfer direction form one fixed actual
reserve graph. Bounded integer coefficients are realized by distinct selected
vertices, preserving ordinary loads and every selected reserve degree. -/
theorem exists_integer_transfer_graph_assembly {K I O : Type*}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (heven : Even (Fintype.card I)) (v : K → I → ℤ)
    (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1) (hzero : ∀ k, ∑ i, v k i = 0)
    (cap : K → ℕ) (R : (Σ k, Fin (cap k)) → Bool → Finset O) (H : SimpleGraph (I ⊕ O)) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ u : (Σ k, Fin (cap k)), Bool × Bool)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ a b, ¬Γ.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = Fintype.card I/2+(R u b).card) ∧
      Fintype.card ((Σ k, Fin (cap k)) × Bool) = 2*(∑ k, cap k) ∧
      ∀ coeff : K → ℤ, (∀ k, |coeff k| ≤ (cap k : ℤ)) →
      ∃ s : (Σ k, Fin (cap k)) → Bool → Bool,
        Function.Injective (fun p : ((Σ k, Fin (cap k)) × Bool) =>
          (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))) ∧
        (∀ u b,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree (Sum.inr (u,b)) =
              Fintype.card I/2+(R u b).card) ∧
        (∀ o : O,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inr o)) : ℤ) =
            (H.degree (Sum.inr o) : ℤ)+∑ u : (Σ k, Fin (cap k)), ∑ b : Bool,
              if o ∈ R u b then (1 : ℤ) else 0) ∧
        ∀ i : I,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - Fintype.card (Σ k, Fin (cap k)) =
            ∑ k, coeff k*v k i := by
  classical
  let U := Σ k, Fin (cap k)
  choose G hdeg hind hord hbase hswitch using fun u : U =>
    exists_two_pair_transfer_graph heven (v u.1) (hv u.1) (hzero u.1) (R u)
  obtain ⟨Γ,hΓbase,hΓedge,hΓsame,hΓcross,hΓdeg⟩ := exists_reserve_graph_amalgamation H G
  have hΓind : ∀ a b, ¬Γ.Adj (Sum.inr a) (Sum.inr b) := by
    rintro ⟨u,a⟩ ⟨w,b⟩
    by_cases hu : u = w
    · subst w
      exact (hΓsame u a b).not.mpr (hind u a b)
    · exact hΓcross u w hu a b
  have hΓdegree (u : U) (b a : Bool) :
      Γ.degree (Sum.inr ⟨u,(b,a)⟩) = Fintype.card I/2+(R u b).card :=
    (hΓdeg u (b,a)).trans (hdeg u b a)
  refine ⟨Γ,hΓbase,hΓind,hΓdegree,?_,?_⟩
  · simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,Fintype.card_fin]
    ring
  · intro coeff hcoeff
    choose δ hδ hδsum using fun k => exists_bounded_signed_unit_sum (cap k) (coeff k) (hcoeff k)
    choose s hs using fun u : U => hswitch u (δ u.1 u.2) (hδ u.1 u.2)
    let f : (U × Bool) → (Σ _u : U, Bool × Bool) := fun p => ⟨p.1,(p.2,s p.1 p.2)⟩
    refine ⟨s,?_,?_,?_,?_⟩
    · intro p q hpq
      exact congrArg (fun a : (Σ _u : U, Bool × Bool) => (a.1,a.2.1)) hpq
    · intro u b
      exact (independent_reserve_selection_degree Γ hΓind f (u,b)).trans (hΓdegree u b (s u b))
    · intro o
      have hh := reserve_selection_base_degree_sum Γ H hΓbase f (Sum.inr o)
      simp only [f,Fintype.sum_prod_type,hΓedge] at hh
      have hload : (∑ u : U, ∑ b : Bool,
          if (G u).Adj (Sum.inl (Sum.inr o)) (Sum.inr (b,s u b)) then (1 : ℤ) else 0) =
          ∑ u : U, ∑ b : Bool, if o ∈ R u b then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        exact hord u (s u) o
      rw [hload] at hh
      exact hh
    · intro i
      have hh := reserve_selection_base_degree_sum Γ H hΓbase f (Sum.inl i)
      simp only [f,Fintype.sum_prod_type,hΓedge] at hh
      have hload : (∑ u : U, ∑ b : Bool,
          if (G u).Adj (Sum.inl (Sum.inl i)) (Sum.inr (b,s u b)) then (1 : ℤ) else 0) - Fintype.card U =
          ∑ k, coeff k*v k i := by
        calc
          _ = ∑ u : U, ((∑ b : Bool,
              if (G u).Adj (Sum.inl (Sum.inl i)) (Sum.inr (b,s u b)) then (1 : ℤ) else 0)-1) := by
            rw [Finset.sum_sub_distrib]
            simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
          _ = ∑ u : U, δ u.1 u.2*v u.1 i := Finset.sum_congr rfl (fun u _ => hs u i)
          _ = _ := by
            rw [Fintype.sum_sigma]
            simp only [← Finset.sum_mul,hδsum]
      rw [hh]
      linarith only [hload]
end BinaryAdjacencyRank
