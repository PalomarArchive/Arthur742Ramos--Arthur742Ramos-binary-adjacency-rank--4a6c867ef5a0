module
public import BinaryAdjacencyRank.SourceReservePattern
public import BinaryAdjacencyRank.UniformSourceReserveCounts
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The complete source reserve supplies the internal graph interface,
including both calibrated means and its actual candidate/selection counts. -/
theorem eventually_exists_source_reserve_pattern :
    ∀ᶠ r : ℝ in atTop, ∀ t h M : ℕ, Even t →
      Real.exp ((49/100:ℝ)*Real.log r) ≤ (t:ℝ) →
      (t:ℝ) ≤ Real.exp ((55/100:ℝ)*Real.log r) →
      (M:ℝ) ≤ Real.exp ((56/100:ℝ)*Real.log r) →
      r ≤ h → (t:ℝ)*(Real.log r)^2 ≤ M → Nonempty (SourceReservePattern r t h M) := by
  obtain ⟨B,hB,hconstruction⟩ := exists_uniform_source_completed_reserve
  filter_upwards [hconstruction,eventually_uniform_source_reserve_counts B 1 hB.le (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))] with r hconstruct hcounts hL
  intro t h M ht htlo htup hMup hh hMlo
  obtain ⟨J,k,m,cap,p,q,C,ℓ,hcap,hpanel,hpairs,hpairsSmall,hside,hbal,hmean,data⟩ :=
    hconstruct t h M ht htlo htup hMup hh hMlo
  obtain ⟨p₀,d,RT,RP,RF,hcal,data⟩ := data
  obtain ⟨hparity,hd,htd,hdh,hp₀,hRT,hRPp,hRPq,hRF,hctrlcal,hordcal⟩ := hcal
  let T := Σ j, Fin (cap j)
  let AT := Σ _u : T, Bool × Bool
  let CT := T × Bool
  let AP := Σ u : (Fin k ⊕ Fin m) × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
  let CP := Σ u : (Fin k ⊕ Fin m) × Bool, (Fin (p u.1) ⊕ Fin (q u.1))
  let Q := (AT ⊕ AP) ⊕ Fin p₀
  let R := (CT ⊕ CP) ⊕ Fin p₀
  classical
  letI : DecidableEq Q := Classical.decEq _
  obtain ⟨H,sT₀,sP₀,hrows,hempty,hRcard,hQcard,hinj,hres,hord,hctrl,hcorrect⟩ := data
  let fT₀ : CT → AT := fun x => ⟨x.1,(x.2,sT₀ x.1 x.2)⟩
  let fP₀ : CP → AP := fun x => ⟨x.1,(sP₀ x.1.1 x.1.2,x.2)⟩
  let f₀ : R → Q := Sum.map (Sum.map fT₀ fP₀) id
  let sizeT : ℝ := ((2*(∑ j, cap j):ℕ):ℝ)
  let sizeP : ℝ := ((∑ j, 2*(p j+q j):ℕ):ℝ)
  let n : ℝ := 2*sizeT+2*sizeP+p₀
  have hsT : 0 ≤ sizeT := by dsimp [sizeT]; positivity
  have hsP : 0 ≤ sizeP := by dsimp [sizeP]; positivity
  obtain ⟨_,_,_,hn,_⟩ := hcounts t M sizeT sizeP p₀ h n 0 1
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hsT htup hMup hcap hpanel hh hp₀
    (Real.exp_pos _).le (by dsimp [n]; linarith) (by norm_num) (by simpa only [one_pow] using hL)
  have hfour : (∑ j, 4*(p j+q j))=2*(∑ j, 2*(p j+q j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hQc : (Fintype.card Q:ℝ)=n := by
    rw [hQcard,hfour]
    dsimp only [n,sizeT,sizeP]
    push_cast
    ring
  have hRc : (Fintype.card R:ℝ)=sizeT+sizeP+p₀ := by
    rw [hRcard]
    dsimp only [sizeT,sizeP]
    push_cast
    rfl
  have hRbound : (Fintype.card R:ℝ) ≤ Real.exp ((85/100:ℝ)*Real.log r) := by
    apply le_trans ?_ hn
    rw [hRc]
    dsimp only [n]
    linarith only [hsT,hsP]
  have hOrdReal (o : Fin h) : ((H.comap (Sum.map id f₀)).degree (.inl (.inr o)):ℝ)=
      (∑ a : T, ∑ b : Bool, if o ∈ RT a b then (1:ℝ) else 0)+
      (∑ a : (Fin k ⊕ Fin m) × Bool, ∑ b : Fin (p a.1) ⊕ Fin (q a.1), if o ∈ RP a b then (1:ℝ) else 0)+
      ∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0 := by
    exact_mod_cast hord o
  have hCtrlReal (i : Fin t) : ((H.comap (Sum.map id f₀)).degree (.inl (.inl i)):ℝ)=
      (Fintype.card T:ℝ)+(∑ j, (ℓ j i:ℝ))+p₀ := by
    exact_mod_cast hctrl i
  have hTcard : Fintype.card T=∑ j, cap j := by simp only [T,Fintype.card_sigma,Fintype.card_fin]
  let mean : ℝ := sizeT/2+(∑ j, 2*(p j:ℝ)*q j)/t+p₀
  refine ⟨{
    Q := Q
    fintypeQ := inferInstance
    decidableEqQ := Classical.decEq _
    R := R
    fintypeR := inferInstance
    decidableEqR := Classical.decEq _
    target := d
    target_even := hd
    selected_even := ?_
    H := H
    main_empty := hempty
    baseline := f₀
    baseline_injective := hinj
    baseline_reserve_degree := hres
    baseline_row_zero := hrows
    ordinary_calibration := ?_
    controller_mean := mean
    target_calibration := ?_
    controller_calibration := ?_
    reserve_card_bound := hQc.le.trans hn
    selected_card_bound := hRbound
    correction := ?_ }⟩
  · rw [hRcard]
    simpa only [Nat.add_assoc] using hparity
  · intro o
    rw [hOrdReal]
    convert hordcal o using 1 <;> congr 1 <;> ring
  · convert hctrlcal using 1 <;> dsimp only [mean,sizeT] <;> congr 1 <;> ring
  · intro i
    rw [hCtrlReal,hTcard]
    have heq : |((∑ j, cap j:ℕ):ℝ)+(∑ j, (ℓ j i:ℝ))+p₀-mean|=
        |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| := by
      dsimp only [mean,sizeT]
      push_cast
      congr 1
      ring
    rw [heq]
    exact (hmean i).trans hpairsSmall
  · intro u hu heven
    obtain ⟨sT,sP,hsinj,hsres,hsord,hsctrl⟩ := hcorrect u hu heven
    let fT : CT → AT := fun x => ⟨x.1,(x.2,sT x.1 x.2)⟩
    let fP : CP → AP := fun x => ⟨x.1,(sP x.1.1 x.1.2,x.2)⟩
    exact ⟨Sum.map (Sum.map fT fP) id,hsinj,hsres,hsord,hsctrl⟩
end BinaryAdjacencyRank
