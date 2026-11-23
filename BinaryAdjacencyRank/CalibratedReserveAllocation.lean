module
public import BinaryAdjacencyRank.FullReserveOrdinaryAllocation
public import BinaryAdjacencyRank.ReserveCalibration
public import BinaryAdjacencyRank.ReserveOrdinaryIncidences
public import BinaryAdjacencyRank.PanelIncidenceTotals
public import BinaryAdjacencyRank.ControllerDegreeBounds
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite target-degree calibration and the one global ordinary
allocation can be performed together before any controller defect is known. -/
theorem exists_calibrated_full_reserve_allocation {K J : Type*} [Fintype K] [Fintype J]
    (t h : ℕ) (ht : Even t) (htpos : 0 < t) (hh : 16 ≤ h)
    (hth : (t:ℝ) ≤ (h:ℝ)/4) (cap : K → ℕ) (p q : J → ℕ)
    (hp : ∀ j, (p j:ℝ) ≤ (t:ℝ)/8) (hq : ∀ j, (q j:ℝ) ≤ (t:ℝ)/8)
    (hsmall : ((2*(∑ k, cap k):ℕ):ℝ)+((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ (h:ℝ)/1000) :
    ∃ p₀ d : ℕ,
    ∃ RT : (Σ k, Fin (cap k)) → Bool → Finset (Fin h),
    ∃ RP : ∀ u : J × Bool, (Fin (p u.1) ⊕ Fin (q u.1)) → Finset (Fin h),
    ∃ RF : Fin p₀ → Finset (Fin h),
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
          (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ)| ≤ 3 := by
  classical
  let str := 2*(∑ k, cap k)
  let bp := ∑ j, 2*(p j+q j)
  let β := (∑ j, 2*(p j:ℝ)*q j)/(t:ℝ)
  have htR : (0:ℝ) < t := by exact_mod_cast htpos
  obtain ⟨hβ₀,hβ⟩ := panel_family_baseline_mean_bound (t:ℝ) htR p q hp hq
  have hβ' : β ≤ (bp:ℝ)/16 := by
    simpa only [bp,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using hβ
  obtain ⟨p₀,d,hparity,hdpar,htd,hdh,hp₀,hctrl,hord⟩ :=
    exists_even_reserve_calibration h t str bp hh hth hsmall β hβ₀ hβ'
  obtain ⟨RT,RP,RF,hRT,hRPp,hRPq,hRF,hloads⟩ :=
    exists_full_reserve_ordinary_allocation t h d p₀ (by omega) hdh cap p q
  have hpd (j : J) : p j ≤ d := by
    have hh' : (p j:ℝ) ≤ t := by nlinarith only [hp j,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    exact (by exact_mod_cast hh' : p j ≤ t).trans htd
  have hqd (j : J) : q j ≤ d := by
    have hh' : (q j:ℝ) ≤ t := by nlinarith only [hq j,(Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    exact (by exact_mod_cast hh' : q j ≤ t).trans htd
  let cost : ℝ := 2*(∑ k, (cap k:ℝ))*((d-t/2:ℕ):ℝ)+
    (∑ j, (2*(p j:ℝ)*((d-q j:ℕ):ℝ)+2*(q j:ℝ)*((d-p j:ℕ):ℝ)))+
    (p₀:ℝ)*((d-t:ℕ):ℝ)
  have hβid : (t:ℝ)*β = ∑ j, 2*(p j:ℝ)*q j := by dsimp [β]; field_simp
  have hcost : cost = ((str:ℝ)+bp+p₀)*d-(str:ℝ)*t/2-2*(t:ℝ)*β-(p₀:ℝ)*t := by
    have he := reserve_ordinary_incidence_total t (∑ k, cap k) p₀ d ht htd p q hpd hqd
    dsimp only [cost,str,bp]
    rw [show 2*(t:ℝ)*β = 2*((t:ℝ)*β) by ring,hβid]
    convert he using 1 <;>
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat] <;> ring
  have hord' : |(((h:ℝ)+t-1)/2+cost/h)-(d:ℝ)| ≤ 2 := by rwa [hcost]
  refine ⟨p₀,d,RT,RP,RF,hparity,hdpar,htd,hdh,hp₀,hRT,hRPp,hRPq,hRF,hctrl,?_⟩
  intro o
  have hl : |((∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
      (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
      (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-cost/h| ≤ 1 := hloads o
  have heq : (((h:ℝ)+t-1)/2+
      (∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
      (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
      (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-(d:ℝ) =
      (((h:ℝ)+t-1)/2+cost/h-(d:ℝ))+
        (((∑ u : (Σ k, Fin (cap k)), ∑ b : Bool, if o ∈ RT u b then (1:ℝ) else 0)+
          (∑ u : J × Bool, ∑ a : Fin (p u.1) ⊕ Fin (q u.1), if o ∈ RP u a then (1:ℝ) else 0)+
          (∑ a : Fin p₀, if o ∈ RF a then (1:ℝ) else 0))-cost/h) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans (by linarith only [hord',hl])
end BinaryAdjacencyRank
