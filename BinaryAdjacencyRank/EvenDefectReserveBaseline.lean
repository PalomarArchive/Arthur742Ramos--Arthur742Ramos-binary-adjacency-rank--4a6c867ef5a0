module
public import BinaryAdjacencyRank.FullReserveGraphConstruction
public import BinaryAdjacencyRank.EvenDefectCorrection
public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The calibrated baseline controller loads are retained while the
complete actual transfer, panel and fixed reserve is chosen
before the target and corrects every bounded even-total controller defect.
Selected reserve degrees and all ordinary loads stay fixed. -/
theorem exists_even_defect_full_reserve_with_baseline_loads {K : Type*} [Fintype K] [DecidableEq K]
    (t h d p₀ k m M : ℕ) (ht : Even t) (htd : t ≤ d)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, p j ≤ t) (hq : ∀ j, q j ≤ t)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (htpos : 0 < t) (hpairs : k+m ≤ M) (hcapacity : t*M ≤ 2*(m*2^k))
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i:ℝ)| ≤ 3*(M:ℝ)) →
      ∃ a : K → ℤ, (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
    (RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h))
    (hRT : ∀ u b, (RT u b).card = d-t/2)
    (RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h))
    (hRPp : ∀ u a, (RP u (Sum.inl a)).card = d-q u.1)
    (hRPq : ∀ u a, (RP u (Sum.inr a)).card = d-p u.1)
    (RF : Fin p₀ → Finset (Fin h)) (hRF : ∀ a, (RF a).card = d-t) :
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    ∃ Γ : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ x y, ¬Γ.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (Γ.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (Γ.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((Γ.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((Γ.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  classical
  dsimp only
  obtain ⟨Γ,hbase,hcardP,hcardQ,hrealize⟩ := exists_full_reserve_graph t h d p₀ ht htd
    v hv hzero cap p q hp hq C hCp hCq ℓ hℓ RT hRT RP hRPp hRPq RF hRF
  obtain ⟨sT₀,sP₀,hf₀,hres₀,hord₀,hctrl₀⟩ := hrealize (fun _ => 0) (fun _ => 0)
    (fun _ => by simp) (fun _ => by simp)
  have hctrlbase (i : Fin t) := hctrl₀ i
  simp only [zero_mul,Finset.sum_const_zero,add_zero] at hctrlbase
  refine ⟨Γ,sT₀,sP₀,hbase,hcardP,hcardQ,hf₀,hres₀,hord₀,hctrlbase,?_⟩
  intro u hu heven
  obtain ⟨δ,a,hδ,ha,hrep⟩ := exists_even_defect_reserve_correction t k m M htpos hpairs hcapacity
    ℓ hlo hhi hbal v cap htransfer u hu heven
  obtain ⟨sT,sP,hf,hres,hord,hctrl⟩ := hrealize a δ ha hδ
  refine ⟨sT,sP,hf,hres,?_,?_⟩
  · intro o
    exact_mod_cast (hord o).trans (hord₀ o).symm
  · intro i
    have h₀ := hctrl₀ i
    simp only [zero_mul,Finset.sum_const_zero,add_zero] at h₀
    have h₁ := hctrl i
    have h₂ := hrep i
    linarith only [h₀,h₁,h₂]
end BinaryAdjacencyRank
