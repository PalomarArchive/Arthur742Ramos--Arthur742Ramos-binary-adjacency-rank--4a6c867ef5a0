module
public import BinaryAdjacencyRank.CalibratedReserveAllocation
public import BinaryAdjacencyRank.EvenDefectReserveBaseline
public import BinaryAdjacencyRank.FullReserveParityCompletion
public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A single finite construction calibrates the target and global ordinary
allocation, constructs the complete even-defect corrector, and completes all
candidate reserve rows while preserving every allowed selection. All data
are chosen before any later controller defect. -/
theorem exists_calibrated_completed_full_reserve {K : Type*} [Fintype K] [DecidableEq K]
    (t h k m M : ℕ) (ht : Even t) (htpos : 0 < t) (hh : 16 ≤ h)
    (hth : (t:ℝ) ≤ (h:ℝ)/4)
    (v : K → Fin t → ℤ) (hv : ∀ k i, v k i = -1 ∨ v k i = 0 ∨ v k i = 1)
    (hzero : ∀ k, ∑ i, v k i = 0) (cap : K → ℕ)
    (p q : (Fin k ⊕ Fin m) → ℕ) (hp : ∀ j, (p j:ℝ) ≤ (t:ℝ)/8) (hq : ∀ j, (q j:ℝ) ≤ (t:ℝ)/8)
    (hside : ∀ j, Nonempty (Fin (p j) ⊕ Fin (q j)))
    (hsmall : ((2*(∑ j, cap j):ℕ):ℝ)+((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ (h:ℝ)/1000)
    (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t))
    (hCp : ∀ j a, (C j (Sum.inl a)).card = q j)
    (hCq : ∀ j a, (C j (Sum.inr a)).card = p j)
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hℓ : ∀ j i, ℓ j i = ∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (hpairs : k+m ≤ M) (hcapacity : t*M ≤ 2*(m*2^k))
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2:ℤ)^(j:ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2:ℤ)^k)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i:ℝ)| ≤ 3*(M:ℝ)) →
      ∃ a : K → ℤ, (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
 :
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
  classical
  obtain ⟨p₀,d,RT,RP,RF,hparity,hdpar,htd,hdh,hp₀,hRT,hRPp,hRPq,hRF,hctrlcal,hordcal⟩ :=
    exists_calibrated_full_reserve_allocation t h ht htpos hh hth cap p q hp hq hsmall
  refine ⟨p₀,d,RT,RP,RF,⟨hparity,hdpar,htd,hdh,hp₀,hRT,hRPp,hRPq,hRF,hctrlcal,hordcal⟩,?_⟩
  dsimp only
  have hp' (j) : p j ≤ t := by
    have hh' : (p j:ℝ) ≤ t := by nlinarith only [hp j,(Nat.cast_nonneg t : (0:ℝ)≤t)]
    exact_mod_cast hh'
  have hq' (j) : q j ≤ t := by
    have hh' : (q j:ℝ) ≤ t := by nlinarith only [hq j,(Nat.cast_nonneg t : (0:ℝ)≤t)]
    exact_mod_cast hh'
  obtain ⟨Γ,sT₀,sP₀,hbase,hcardP,hcardQ,hf₀,hres₀,hord₀,hctrl₀,hcorrect⟩ :=
    exists_even_defect_full_reserve_with_baseline_loads t h d p₀ k m M ht htd v hv hzero cap
      p q hp' hq' C hCp hCq ℓ hℓ htpos hpairs hcapacity hlo hhi hbal htransfer RT hRT RP hRPp hRPq RF hRF
  let T := Σ j, Fin (cap j)
  let AT := Σ _u : T, Bool × Bool
  let CT := T × Bool
  let AP := Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
  let CP := Σ u : (Fin k ⊕ Fin m) × Bool, Fin (p u.1) ⊕ Fin (q u.1)
  let Q := (AT ⊕ AP) ⊕ Fin p₀
  letI : DecidableEq Q := Classical.decEq _
  let P := (CT ⊕ CP) ⊕ Fin p₀
  let State := (T → Bool → Bool) × ((Fin k ⊕ Fin m) → Bool → Bool)
  let f : State → P → Q := fun s => Sum.map
    (Sum.map (fun x : CT => (⟨x.1,(x.2,s.1 x.1 x.2)⟩ : AT))
      (fun x : CP => (⟨x.1,(s.2 x.1.1 x.1.2,x.2)⟩ : AP))) id
  let s₀ : State := (sT₀,sP₀)
  have heven (c : P) : Even ((Γ.comap (Sum.map id (f s₀))).degree (Sum.inr c)) := by
    rw [hres₀ c]
    exact hdpar
  obtain ⟨H,hrows,hmain,hcomap,hdegree⟩ :=
    full_reserve_selection_parity_completion cap p q p₀ hside Γ s₀ heven
  refine ⟨H,sT₀,sP₀,hrows,?_,hcardP,hcardQ,hf₀,?_,?_,?_,?_⟩
  · intro x y h
    exact hbase x y ((hmain x y).mp h)
  · intro c
    rw [hdegree s₀]
    exact hres₀ c
  · intro o
    rw [hdegree s₀]
    exact hord₀ o
  · intro i
    rw [hdegree s₀]
    exact hctrl₀ i
  · intro u hu he
    obtain ⟨sT,sP,hf,hres,hord,hctrl⟩ := hcorrect u hu he
    let s : State := (sT,sP)
    refine ⟨sT,sP,hf,?_,?_,?_⟩
    · intro c
      rw [hdegree s]
      exact hres c
    · intro o
      rw [hdegree s,hdegree s₀]
      exact hord o
    · intro i
      rw [hdegree s,hdegree s₀]
      exact hctrl i
end BinaryAdjacencyRank
