module
public import BinaryAdjacencyRank.ReserveOrdinaryAllocation
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A single cyclic allocation gives the full reserve its ordinary
neighbor counts, with only one unit of load error across all components. -/
theorem exists_full_reserve_ordinary_allocation {K J : Type*} [Fintype K] [Fintype J]
    (t h d p₀ : ℕ) (hh : 0 < h) (hd : d ≤ h)
    (cap : K → ℕ) (p q : J → ℕ) :
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      ∀ o : Fin h,
        |((∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-
          (2*(∑ k, (cap k:ℝ))*((d-t/2:ℕ):ℝ)+
            (∑ j, (2*(p j:ℝ)*((d-q j:ℕ):ℝ)+2*(q j:ℝ)*((d-p j:ℕ):ℝ)))+
            (p₀:ℝ)*((d-t:ℕ):ℝ))/h| ≤ 1 := by
  classical
  let T := Σ k, Fin (cap k)
  let CT := T × Bool
  let CP := Σ u : J × Bool, Fin (p u.1) ⊕ Fin (q u.1)
  let P := (CT ⊕ CP) ⊕ Fin p₀
  let req : P → ℕ := Sum.elim (Sum.elim (fun _ => d-t/2)
    (fun a : CP => Sum.elim (fun _ => d-q a.1.1) (fun _ => d-p a.1.1) a.2)) (fun _ => d-t)
  have hreq : ∀ a, req a ≤ h := by
    rintro ((a|⟨u,a|a⟩)|a) <;> dsimp [req] <;> exact (Nat.sub_le _ _).trans hd
  obtain ⟨R,hR,hcols⟩ := exists_balanced_reserve_ordinary_sets h hh req hreq
  let RT : T → Bool → Finset (Fin h) := fun u b => R (Sum.inl (Sum.inl (u,b)))
  let RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h) :=
    fun u a => R (Sum.inl (Sum.inr ⟨u,a⟩))
  let RF : Fin p₀ → Finset (Fin h) := fun a => R (Sum.inr a)
  have hsum : (∑ a : P, (req a:ℝ)) =
      2*(∑ k, (cap k:ℝ))*((d-t/2:ℕ):ℝ)+
        (∑ j, (2*(p j:ℝ)*((d-q j:ℕ):ℝ)+2*(q j:ℝ)*((d-p j:ℕ):ℝ)))+
        (p₀:ℝ)*((d-t:ℕ):ℝ) := by
    simp only [P,CT,CP,T,req,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_prod_type,Fintype.sum_sigma,Fintype.sum_bool,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,
      nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,
      Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
    simp only [mul_assoc,mul_comm,mul_left_comm,add_assoc,add_comm,add_left_comm]
  refine ⟨RT,RP,RF,(fun u b => hR (Sum.inl (Sum.inl (u,b)))),
    (fun u a => hR (Sum.inl (Sum.inr ⟨u,Sum.inl a⟩))),
    (fun u a => hR (Sum.inl (Sum.inr ⟨u,Sum.inr a⟩))),(fun a => hR (Sum.inr a)),?_⟩
  intro o
  have hc := hcols o
  rw [hsum] at hc
  simpa only [P,CT,CP,T,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,RT,RP,RF] using hc
end BinaryAdjacencyRank
