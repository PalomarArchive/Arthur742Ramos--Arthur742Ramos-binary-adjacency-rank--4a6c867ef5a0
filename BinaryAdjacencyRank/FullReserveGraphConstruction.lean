module
public import BinaryAdjacencyRank.ThreeReserveAmalgamation
public import BinaryAdjacencyRank.IntegerTransferGraphAssembly
public import BinaryAdjacencyRank.PanelGraphAssembly
public import BinaryAdjacencyRank.FixedReserveBaseLoads
public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- One actual reserve graph contains all transfer, paired-panel and
fixed candidates before any correction is chosen. Every bounded coefficient
and ternary panel switch has an injective selection with target reserve
degrees, fixed ordinary loads and the exact controller correction formula. -/
theorem exists_full_reserve_graph {K J : Type*} [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J]
    (t h d p₀ : ℕ) (ht : Even t) (htd : t ≤ d)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : J → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : J → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h))
    (hRT : ∀ u b, (RT u b).card = d-t/2)
    (RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h))
    (hRPp : ∀ u a, (RP u (Sum.inl a)).card = d-q u.1)
    (hRPq : ∀ u a, (RP u (Sum.inr a)).card = d-p u.1)
    (RF : Fin p₀ → Finset (Fin h)) (hRF : ∀ a, (RF a).card = d-t) :
    let T := (Σ k, Fin (cap k))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
      (∀ x y, ¬Γ.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ k, cap k)+(∑ j, 4*(p j+q j))+p₀ ∧
      ∀ (a : K → ℤ) (δ : J → ℤ), (∀ k, |a k| ≤ (cap k:ℤ)) →
        (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) →
        ∃ (sT : T → Bool → Bool) (sP : J → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (Γ.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) : ℤ) =
            (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
            (∑ u : J × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
            ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
          ∀ i : Fin t, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)) : ℤ) =
            Fintype.card T+(∑ j, ℓ j i)+p₀+(∑ k, a k*v k i)+(∑ j, δ j*ℓ j i) := by
  classical
  dsimp only
  let B := Fin t ⊕ Fin h
  let T := Σ k, Fin (cap k)
  let AT := Σ _u : T, Bool × Bool
  let CT := T × Bool
  let AP := Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
  let CP := Σ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1))
  let Q := (AT ⊕ AP) ⊕ Fin p₀
  let P := (CT ⊕ CP) ⊕ Fin p₀
  letI : DecidableRel (⊥ : SimpleGraph B).Adj := fun _ _ => Classical.propDecidable _
  have hbot (b : B) : ((⊥ : SimpleGraph B).degree b : ℤ) = 0 := by
    rw [(⊥ : SimpleGraph B).degree_eq_sum_if_adj (R := ℤ)]
    simp
  obtain ⟨GT,hTbase,_,hTfull,_,hTsel⟩ := exists_integer_transfer_graph_assembly
    (I := Fin t) (O := Fin h) (by simpa only [Fintype.card_fin] using ht) v hv hzero cap RT (⊥ : SimpleGraph B)
  obtain ⟨GP,hPbase,_,_,hPsel⟩ := exists_paired_panel_graph_assembly p q d
    (fun j => (hp j).trans htd) (fun j => (hq j).trans htd) C hCp hCq RP hRPp hRPq ℓ hℓ (⊥ : SimpleGraph B)
  obtain ⟨GF,hFbase,_,_,_,hFdegree,hFctrl,hFord⟩ := exists_fixed_reserve_graph_with_loads
    (I := Fin t) (O := Fin h) p₀ d (by simpa only [Fintype.card_fin] using htd) RF
    (by simpa only [Fintype.card_fin] using hRF)
  have hTbase' : ∀ x y, ¬GT.Adj (Sum.inl x) (Sum.inl y) := fun x y h => (hTbase x y).mp h
  have hPbase' : ∀ x y, ¬GP.Adj (Sum.inl x) (Sum.inl y) := fun x y h => (hPbase x y).mp h
  obtain ⟨Γ,hΓbase,hΓsel⟩ := exists_three_reserve_selection_amalgamation
    (C₁ := CT) (C₂ := CP) (C₃ := Fin p₀) (⊥ : SimpleGraph B) GT GP GF hTbase' hPbase' hFbase
  have hcardP : Fintype.card P = 2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀ := by
    simp only [P,CT,CP,T,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,
      Fintype.card_fin,Fintype.sum_prod_type,Fintype.sum_bool]
    ring
  have hcardQ : Fintype.card Q = 4*(∑ k, cap k)+(∑ j, 4*(p j+q j))+p₀ := by
    simp only [Q,AT,AP,T,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_sigma,
      Fintype.card_fin,Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_sigma,Fintype.card_fin,Nat.cast_id]
    ring
  refine ⟨Γ,(fun x y h => (hΓbase x y).mp h),hcardP,hcardQ,?_⟩
  intro a δ ha hδ
  obtain ⟨sT,hTinj,hTdeg,hTord,hTctrl⟩ := hTsel a ha
  obtain ⟨sP,hPinj,hPdeg,hPord,hPctrl⟩ := hPsel δ hδ
  refine ⟨sT,sP,?_⟩
  let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
  let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
  have hm := hΓsel fT fP id hTinj hPinj Function.injective_id
  have hid : (Sum.map id id : B ⊕ Fin p₀ → B ⊕ Fin p₀) = id := by funext x; cases x <;> rfl
  have hdegId (b : B ⊕ Fin p₀) : (GF.comap (Sum.map id id)).degree b = GF.degree b := by
    have h₁ := (GF.comap (Sum.map id id)).degree_eq_sum_if_adj (R := ℕ) b
    have h₂ := GF.degree_eq_sum_if_adj (R := ℕ) b
    simp only [Nat.cast_id] at h₁ h₂
    rw [h₁,h₂]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hh : GF.Adj b x <;>
      simp only [SimpleGraph.comap_adj,hid,id_eq,hh,ite_true,ite_false]
  have hFdeg (b : Fin p₀) : (GF.comap (Sum.map id id)).degree (Sum.inr b) = d := by
    rw [hdegId]
    exact hFdegree b
  have hFC (i : Fin t) : ((GF.comap (Sum.map id id)).degree (Sum.inl (Sum.inl i)) : ℤ) = p₀ := by
    rw [hdegId]
    exact congrArg (fun n : ℕ => (n:ℤ)) (hFctrl i)
  have hFO (o : Fin h) : ((GF.comap (Sum.map id id)).degree (Sum.inl (Sum.inr o)) : ℤ) =
      ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0 := by
    rw [hdegId]
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
      congrArg (fun n : ℕ => (n:ℤ)) (hFord o)
  refine ⟨hm.1,?_,?_,?_⟩
  · rintro ((⟨u,b⟩|⟨u,b⟩)|c)
    · rw [hm.2.1]
      have hh := hTdeg u b
      rw [Fintype.card_fin,hRT] at hh
      have hd₂ : t/2 ≤ d := (Nat.div_le_self t 2).trans htd
      exact hh.trans (by omega)
    · exact (hm.2.2.1 ⟨u,b⟩).trans (hPdeg u b)
    · exact (hm.2.2.2.1 c).trans (hFdeg c)
  · intro o
    have hmain := hm.2.2.2.2 (Sum.inr o)
    have hT := hTord o
    have hP := hPord o
    rw [hbot] at hmain hT hP
    rw [hFO] at hmain
    linarith only [hmain,hT,hP]
  · intro i
    have hmain := hm.2.2.2.2 (Sum.inl i)
    have hT := hTctrl i
    have hP := hPctrl i
    rw [hbot] at hmain hT hP
    rw [hFC] at hmain
    linarith only [hmain,hT,hP]
end BinaryAdjacencyRank
