module
public import BinaryAdjacencyRank.ConditionalProductMarginal
public import BinaryAdjacencyRank.SimultaneousColumnConcentration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Swapping the two physical blocks preserves their weighted event mass. -/
theorem finite_product_event_mass_swap {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)] :
    (∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0) =
      ∑ yx : Ξ × Ω, if F yx.2 yx.1 then ν yx.1*μ yx.2 else 0 := by
  have hh := Equiv.sum_comp (Equiv.prodComm Ω Ξ)
    (fun yx : Ξ × Ω => if F yx.2 yx.1 then ν yx.1*μ yx.2 else 0)
  simpa only [Equiv.prodComm_apply,Prod.swap,mul_comm] using hh

/-- If both completion marginals are almost constant and their two bad
probabilities have a strict union budget, one positive-mass compatible pair
avoids both bad events. -/
theorem exists_conditioned_joint_good_pair {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (μ : Ω → ℝ) (ν : Ξ → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (F : Ω → Ξ → Prop) [∀ x, DecidablePred (F x)]
    (c d ε : ℝ) (hc : 0 < c) (hd : 0 < d) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hright : ∀ x, (1-ε)*c ≤ (∑ y, if F x y then ν y else 0) ∧
      (∑ y, if F x y then ν y else 0) ≤ (1+ε)*c)
    (hleft : ∀ y, (1-ε)*d ≤ (∑ x, if F x y then μ x else 0) ∧
      (∑ x, if F x y then μ x else 0) ≤ (1+ε)*d)
    (P : Ω → Prop) [DecidablePred P] (Q : Ξ → Prop) [DecidablePred Q]
    (p q : ℝ) (hP : (∑ x, if P x then μ x else 0) ≤ p)
    (hQ : (∑ y, if Q y then ν y else 0) ≤ q)
    (hsmall : (1+4*ε)*(p+q) < 1) :
    ∃ x y, F x y ∧ 0 < μ x ∧ 0 < ν y ∧ ¬P x ∧ ¬Q y := by
  classical
  let Z := ∑ xy : Ω × Ξ, if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0
  let w : Ω × Ξ → ℝ := fun xy => if F xy.1 xy.2 then μ xy.1*ν xy.2/Z else 0
  have hZ : 0 < Z :=
    (conditioned_product_marginal_density μ ν hμ hμmass F c ε hc hε hεhalf hright).1
  have hw : ∑ xy : Ω × Ξ, w xy = 1 := by
    have he (xy : Ω × Ξ) : w xy = (if F xy.1 xy.2 then μ xy.1*ν xy.2 else 0)/Z := by
      dsimp only [w]
      split_ifs <;> simp
    simp_rw [he]
    rw [← Finset.sum_div]
    exact div_self hZ.ne'
  have hC : 0 ≤ 1+4*ε := by positivity
  have hfirst : (∑ xy : Ω × Ξ, if F xy.1 xy.2 ∧ P xy.1 then μ xy.1*ν xy.2 else 0)/Z ≤ (1+4*ε)*p :=
    (conditioned_product_first_event_bound μ ν hμ hμmass F c ε hc hε hεhalf hright P).trans
      (mul_le_mul_of_nonneg_left hP hC)
  have hsecond : (∑ xy : Ω × Ξ, if F xy.1 xy.2 ∧ Q xy.2 then μ xy.1*ν xy.2 else 0)/Z ≤ (1+4*ε)*q := by
    have hh := conditioned_product_first_event_bound ν μ hν hνmass (fun y x => F x y)
      d ε hd hε hεhalf hleft Q
    have hZswap := finite_product_event_mass_swap μ ν F
    have hNswap := finite_product_event_mass_swap μ ν (fun x y => F x y ∧ Q y)
    rw [← hZswap,← hNswap] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hQ hC)
  let Bad : Ω × Ξ → Prop := fun xy => P xy.1 ∨ Q xy.2
  have hbad : (∑ xy : Ω × Ξ, if Bad xy then w xy else 0) < 1 := by
    have he (xy : Ω × Ξ) :
        (if F xy.1 xy.2 ∧ Bad xy then μ xy.1*ν xy.2 else 0) ≤
        (if F xy.1 xy.2 ∧ P xy.1 then μ xy.1*ν xy.2 else 0) +
        (if F xy.1 xy.2 ∧ Q xy.2 then μ xy.1*ν xy.2 else 0) := by
      have hnonneg := mul_nonneg (hμ xy.1) (hν xy.2)
      by_cases hf : F xy.1 xy.2 <;> by_cases hp : P xy.1 <;> by_cases hq : Q xy.2 <;>
        simp [Bad,hf,hp,hq] <;> linarith only [hnonneg]
    have hs := Finset.sum_le_sum (fun xy (_ : xy ∈ (Finset.univ : Finset (Ω × Ξ))) => he xy)
    rw [Finset.sum_add_distrib] at hs
    have hs' := div_le_div_of_nonneg_right hs hZ.le
    rw [add_div] at hs'
    have hid : (∑ xy : Ω × Ξ, if Bad xy then w xy else 0) =
        (∑ xy : Ω × Ξ, if F xy.1 xy.2 ∧ Bad xy then μ xy.1*ν xy.2 else 0)/Z := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro xy _
      dsimp only [w]
      by_cases hf : F xy.1 xy.2 <;> by_cases hb : Bad xy <;> simp [hf,hb]
    rw [hid]
    have hh := hs'.trans (add_le_add hfirst hsecond)
    exact hh.trans_lt (by nlinarith only [hsmall])
  obtain ⟨⟨x,y⟩,hpos,hgood⟩ := exists_positive_mass_outside_event w hw Bad hbad
  have hF : F x y := by
    by_contra h
    simp only [w,h,ite_false] at hpos
    exact lt_irrefl 0 hpos
  change 0 < (if F x y then μ x*ν y/Z else 0) at hpos
  rw [if_pos hF] at hpos
  have hprod : μ x*ν y ≠ 0 := by
    intro hz
    rw [hz,zero_div] at hpos
    exact lt_irrefl 0 hpos
  have hμpos : 0 < μ x := by
    by_contra h
    have hz : μ x = 0 := le_antisymm (le_of_not_gt h) (hμ x)
    exact hprod (by rw [hz,zero_mul])
  have hνpos : 0 < ν y := by
    by_contra h
    have hz : ν y = 0 := le_antisymm (le_of_not_gt h) (hν y)
    exact hprod (by rw [hz,mul_zero])
  exact ⟨x,y,hF,hμpos,hνpos,fun hp => hgood (Or.inl hp),fun hq => hgood (Or.inr hq)⟩
end BinaryAdjacencyRank
