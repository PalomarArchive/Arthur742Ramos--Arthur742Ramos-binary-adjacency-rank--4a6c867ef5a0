module
public import BinaryAdjacencyRank.IntegerTransferGraphAssembly
public import BinaryAdjacencyRank.ReserveOrdinaryAllocation
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A complete finite zero-sum transfer reserve is fixed before its target:
all bounded targets are realized, all selected reserve degrees equal d,
ordinary loads are fixed and balanced, and exactly two vertices are selected
per capacity unit. -/
theorem exists_zero_sum_transfer_reserve {K : Type*} [Fintype K] [DecidableEq K]
    (t h d : ℕ) (ht : Even t) (hh : 0 < h) (hd : t/2 ≤ d) (hord : d-t/2 ≤ h)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ) (M : ℝ)
    (hrepr : ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ coeff : K → ℤ, (∀ k, |coeff k| ≤ (cap k : ℤ)) ∧ ∀ i, u i = ∑ k, coeff k*v k i)
    (H : SimpleGraph (Fin t ⊕ Fin h)) :
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ (Σ u : (Σ k, Fin (cap k)), Bool × Bool)),
    ∃ load : Fin h → ℕ,
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ a b, ¬Γ.Adj (Sum.inr a) (Sum.inr b)) ∧
      (∀ u b a, Γ.degree (Sum.inr ⟨u,(b,a)⟩) = d) ∧
      Fintype.card ((Σ k, Fin (cap k)) × Bool) = 2*(∑ k, cap k) ∧
      (∀ o : Fin h, |(load o : ℝ)-((2*(∑ k, cap k) : ℕ) : ℝ)*(d-t/2 : ℕ)/h| ≤ 1) ∧
      ∀ u : Fin t → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ s : (Σ k, Fin (cap k)) → Bool → Bool,
        Function.Injective (fun p : ((Σ k, Fin (cap k)) × Bool) =>
          (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))) ∧
        (∀ a b,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree (Sum.inr (a,b)) = d) ∧
        (∀ o : Fin h,
          (Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inr o)) = H.degree (Sum.inr o)+load o) ∧
        ∀ i : Fin t,
          ((Γ.comap (Sum.map id (fun p : ((Σ k, Fin (cap k)) × Bool) =>
            (⟨p.1,(p.2,s p.1 p.2)⟩ : (Σ u : (Σ k, Fin (cap k)), Bool × Bool))))).degree
              (Sum.inl (Sum.inl i)) : ℤ) - (H.degree (Sum.inl i) : ℤ) - Fintype.card (Σ k, Fin (cap k)) = u i := by
  classical
  let U := Σ k, Fin (cap k)
  obtain ⟨R,hR,hRcols⟩ := exists_balanced_reserve_ordinary_sets (P := U × Bool) h hh
    (fun _ => d-t/2) (fun _ => hord)
  obtain ⟨Γ,hΓbase,hΓind,hΓdeg,hcard,hΓswitch⟩ := exists_integer_transfer_graph_assembly (I := Fin t) (O := Fin h) (by simpa only [Fintype.card_fin] using ht) v hv hzero cap
    (fun a b => R (a,b)) H
  let load : Fin h → ℕ := fun o => ∑ p : U × Bool, if o ∈ R p then 1 else 0
  have hdeg (a : U) (b c : Bool) : Γ.degree (Sum.inr ⟨a,(b,c)⟩) = d := by
    rw [hΓdeg,Fintype.card_fin,hR]
    omega
  have hload (o : Fin h) : (load o : ℤ) =
      ∑ a : U, ∑ b : Bool, if o ∈ R (a,b) then (1 : ℤ) else 0 := by
    simp only [load,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Fintype.sum_prod_type]
  refine ⟨Γ,load,hΓbase,hΓind,hdeg,hcard,?_,?_⟩
  · intro o
    have hs : (∑ _p : U × Bool, ((d-t/2 : ℕ) : ℝ)) =
        ((2*(∑ k, cap k) : ℕ) : ℝ)*(d-t/2 : ℕ) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard]
    have hc := hRcols o
    rw [hs] at hc
    simpa only [load,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using hc
  · intro u hu hubound
    obtain ⟨coeff,hcap,hrep⟩ := hrepr u hu hubound
    obtain ⟨s,hinj,hres,hordeg,hctrl⟩ := hΓswitch coeff hcap
    refine ⟨s,hinj,?_,?_,?_⟩
    · intro a b
      rw [hres,Fintype.card_fin,hR]
      omega
    · intro o
      have hh' := hordeg o
      rw [← hload o] at hh'
      exact_mod_cast hh'
    · intro i
      exact (hctrl i).trans (hrep i).symm
end BinaryAdjacencyRank
