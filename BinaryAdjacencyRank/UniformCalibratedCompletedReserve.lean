module
public import BinaryAdjacencyRank.CalibratedCompletedReserve
public import BinaryAdjacencyRank.UniformCompleteTransferDirections
public import BinaryAdjacencyRank.SourceCompletePanelFamily
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- One absolute reserve-size constant supplies all transfer directions,
capacities, literal dyadic panels and balanced controller sets, calibrates
the target, and completes the full physical reserve pattern. The construction
precedes every later bounded even-total defect and retains its baseline. -/
theorem exists_uniform_calibrated_completed_reserve :
    ∃ B : ℝ, 0 < B ∧ ∀ t h M : ℕ, Even t → 512 ≤ t → 16 ≤ h →
      (t:ℝ) ≤ (h:ℝ)/4 → 4*t ≤ M →
      (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M →
      B*(M:ℝ)*Real.sqrt (t:ℝ)+32*(M:ℝ)+2*t ≤ (h:ℝ)/1000 →
    ∃ J k m : ℕ, ∃ cap : (Fin J ⊕ Fin (t-1)) → ℕ,
    ∃ p q : (Fin k ⊕ Fin m) → ℕ,
    ∃ C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ,
      ((2*(∑ j, cap j):ℕ):ℝ) ≤ B*(M:ℝ)*Real.sqrt (t:ℝ) ∧
      ((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ 32*(M:ℝ)+2*t ∧
      k+m ≤ M ∧ ((k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 ∧
      (∀ j, 0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8) ∧
      (∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1) ∧
      (∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((k+m:ℕ):ℝ)) ∧
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
      (
      Even (h+t+2*(∑ k, cap k)+(∑ j, 2*(p j+q j))+p₀) ∧ Even d ∧ t ≤ d ∧ d ≤ h ∧
      (p₀:ℝ) ≤ 4*((2*(∑ k, cap k):ℕ):ℝ)^2/h+16*((∑ j, 2*(p j+q j):ℕ):ℝ)+1 ∧
      (∀ u b, (RT u b).card = d-t/2) ∧
      (∀ u a, (RP u (Sum.inl a)).card = d-q u.1) ∧
      (∀ u a, (RP u (Sum.inr a)).card = d-p u.1) ∧
      (∀ a, (RF a).card = d-t) ∧
      |(d:ℝ)-(((h:ℝ)+t-1)/2+((2*(∑ k, cap k):ℕ):ℝ)/2+
        (∑ j, 2*(p j:ℝ)*q j)/t+p₀)| ≤ 1 ∧
      ∀ o : Fin h,
        |(((h:ℝ)+t-1)/2+
          (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3
      ) ∧
    let T := (Σ j, Fin (cap j))
    let AT := (Σ _u : T, Bool × Bool)
    let CT := T × Bool
    let AP := (Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1)))
    let CP := (Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1)))
    let Q := (AT ⊕ AP) ⊕ Fin p₀
  letI : DecidableEq Q := Classical.decEq _
    let P := (CT ⊕ CP) ⊕ Fin p₀
    letI : DecidableEq Q := Classical.decEq _
    ∃ H : SimpleGraph ((Fin t ⊕ Fin h) ⊕ Q),
    ∃ (sT₀ : T → Bool → Bool) (sP₀ : (Fin k ⊕ Fin m) → Bool → Bool),
      let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
      let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
      let f₀ : P → Q := Sum.map (Sum.map fT₀ fP₀) id
      (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : (Fin t ⊕ Fin h) → (Fin t ⊕ Fin h) ⊕ Q)) ∪
        (Finset.univ.image f₀).image Sum.inr), H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ x y, ¬H.Adj (Sum.inl x) (Sum.inl y)) ∧
      Fintype.card P = 2*(∑ j, cap j)+(∑ j, 2*(p j+q j))+p₀ ∧
      Fintype.card Q = 4*(∑ j, cap j)+(∑ j, 4*(p j+q j))+p₀ ∧
      Function.Injective f₀ ∧
      (∀ c : P, (H.comap (Sum.map id f₀)).degree (Sum.inr c) = d) ∧
      (∀ o : Fin h, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o)):ℤ) =
        (∑ u : T, ∑ b : Bool, if o ∈ RT u b then (1:ℤ) else 0)+
        (∑ u : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u b then (1:ℤ) else 0)+
        ∑ b : Fin p₀, if o ∈ RF b then (1:ℤ) else 0) ∧
      (∀ i : Fin t, ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ) =
        Fintype.card T+(∑ j, ℓ j i)+p₀) ∧
      ∀ u : Fin t → ℤ, (∀ i, |u i| ≤ (M:ℤ)) → Even (∑ i, u i) →
        ∃ (sT : T → Bool → Bool) (sP : (Fin k ⊕ Fin m) → Bool → Bool),
          let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
          let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
          let f : P → Q := Sum.map (Sum.map fT fP) id
          Function.Injective f ∧
          (∀ c : P, (H.comap (Sum.map id f)).degree (Sum.inr c) = d) ∧
          (∀ o : Fin h, (H.comap (Sum.map id f)).degree (Sum.inl (Sum.inr o)) =
            (H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inr o))) ∧
          ∀ i : Fin t, ((H.comap (Sum.map id f)).degree (Sum.inl (Sum.inl i)):ℤ) =
            ((H.comap (Sum.map id f₀)).degree (Sum.inl (Sum.inl i)):ℤ)+u i := by
  obtain ⟨B,hB,hdirs⟩ := exists_uniform_complete_transfer_directions
  refine ⟨B,hB,?_⟩
  intro t h M ht htlarge hh hth hM hML hsmall
  have htpos : 0 < t := by omega
  have hM' : (t:ℝ) ≤ M := by exact_mod_cast (show t ≤ M by omega)
  obtain ⟨J,v,cap,hv,hzero,hcap,hrepr⟩ := hdirs t M ht htpos hM' hML
  obtain ⟨k,m,p,q,C,ℓ,hside,hpanel,hpairs,hpairsSmall,hcapacity,hCp,hCq,hℓ,hlo,hhi,hbal,hmean⟩ :=
    exists_source_complete_panel_family t M htlarge hM
  have hsmall' : ((2*(∑ j, cap j):ℕ):ℝ)+((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ (h:ℝ)/1000 := by
    linarith only [hsmall,hcap,hpanel]
  have hsideNonempty (j : Fin (2*k) ⊕ Fin m) : Nonempty (Fin (p j) ⊕ Fin (q j)) :=
    ⟨Sum.inl ⟨0,(hside j).1⟩⟩
  have hreserve := exists_calibrated_completed_full_reserve t h (2*k) m M ht htpos hh hth
    v hv hzero cap p q (fun j => (hside j).2.2.1) (fun j => (hside j).2.2.2) hsideNonempty
    hsmall' C hCp hCq ℓ hℓ hpairs hcapacity hlo hhi hbal hrepr
  exact ⟨J,2*k,m,cap,p,q,C,ℓ,hcap,hpanel,hpairs,hpairsSmall,hside,hbal,hmean,hreserve⟩
end BinaryAdjacencyRank
