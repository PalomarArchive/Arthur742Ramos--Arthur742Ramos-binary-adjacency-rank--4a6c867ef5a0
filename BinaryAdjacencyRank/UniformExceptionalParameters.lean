module
public import BinaryAdjacencyRank.SourceExceptionalCutoff
public import BinaryAdjacencyRank.UniformSourcePowerBudgets
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A single source threshold verifies the genericity entropy and all
exceptional-dimension cutoff hypotheses uniformly for every terminal class.
The absolute exponents are u=1/2, a=1/16, b=1/4 and c=1/64. -/
theorem eventually_uniform_source_exceptional_parameters (c₀ C A κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/16) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hκ : κ ≤ 1/1000000) :
    ∀ᶠ r : ℝ in atTop, ∀ (F a z n s H B : ℝ) (m ell : ℕ),
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → a ≤ 1 → a*r ≤ z →
      Real.exp ((99/100:ℝ)*Real.log r) ≤ z →
      0 ≤ n → n ≤ Real.exp ((85/100:ℝ)*Real.log r) →
      0 ≤ s → s ≤ Real.exp ((1/100:ℝ)*Real.log r) →
      (m:ℝ) ≤ Real.exp ((51/100:ℝ)*Real.log r) →
      (ell:ℝ) ≤ a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8 →
      0 ≤ H → H ≤ A*r*Real.log r → B ≤ (n+s)*Real.log 2+2*κ*z →
      let t := ((ell-1:ℕ):ℝ)*Real.log 2
      let q := ⌈4*H/((1/4:ℝ)*z)⌉₊+1
      (c₀/F)*z*Real.exp (-C*F^2) ≤ z/16 ∧
      (m:ℝ)*Real.log 2+B ≤ (1/2:ℝ)*z/2 ∧
      ((m+m:ℕ):ℝ)*Real.log 2+B+Real.log 2 ≤ ((1/16:ℝ)-1/64)*z ∧
      ((m+m:ℕ):ℝ)*Real.log 2+B ≤ ((1/2:ℝ)-1/4)*z ∧
      0 ≤ t ∧ 1 ≤ (1/4:ℝ)*z-t ∧ 8 ≤ (1/64:ℝ)*z ∧
      t*(q:ℝ) ≤ (1/64:ℝ)*z/4 ∧
      2*H-((1/4:ℝ)*z-t)*((q+1:ℕ):ℝ) ≤ -(1/64:ℝ)*z := by
  let δ := min (1/10000:ℝ) (1/(256*(16*A+2)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ ≤ 1/10000 := min_le_left _ _
  have hδ₂ : δ*(16*A+2) ≤ 1/256 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right (1/10000:ℝ) (1/(256*(16*A+2))))
      (show 0 ≤ 16*A+2 by positivity)
    convert hh using 1 <;> field_simp <;> ring
  filter_upwards [eventually_uniform_source_logarithmic_budgets c₀ δ hc₀ hδ,
    eventually_uniform_power_comparison (85/100) (99/100) (1/100000) (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (1/100) (99/100) (1/100000) (by norm_num) (by norm_num),
    eventually_uniform_power_comparison (51/100) (99/100) (1/100000) (by norm_num) (by norm_num),
    eventually_constant_power_margin (100000*Real.log 2) 0 (99/100) (by norm_num),
    eventually_constant_power_margin 10000 0 (99/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),eventually_gt_atTop (0:ℝ)]
    with r hgroup hnsmall hssmall hmsmall hlogsmall hzlarge hL hr
  intro F a z n s H B m ell hF hcube ha ha₁ har hz hn₀ hn hs₀ hs hm hell hH hHup hB
  dsimp only
  have hzpos : 0 < z := (Real.exp_pos _).trans_le hz
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hn' := hnsmall n z hn hz
  have hs' := hssmall s z hs hz
  have hm' := hmsmall m z hm hz
  have hlog' : Real.log 2 ≤ z/100000 := by
    norm_num only [zero_mul,Real.exp_zero,mul_one] at hlogsmall
    have hh := hlogsmall.trans hz
    linarith only [hh]
  have hzbig : 10000 ≤ z := by
    norm_num only [zero_mul,Real.exp_zero,mul_one] at hzlarge
    exact hzlarge.trans hz
  have hlog₂ : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  have hlog₂₁ : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    linarith only [hh]
  have hB' : B ≤ z/10000 := by
    have hh := mul_le_mul_of_nonneg_left hlog₂₁ (add_nonneg hn₀ hs₀)
    have hκ' := mul_le_mul_of_nonneg_right hκ hzpos.le
    nlinarith only [hB,hh,hn',hs',hκ',hzpos]
  have hFlog : F ≤ Real.log r := by
    have hh : F ≤ F^3 := by simpa only [pow_one] using pow_le_pow_right₀ hF (show 1≤3 by decide)
    exact hh.trans hcube
  have hE₁ : Real.exp (-C*F^2) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have hh := mul_nonneg hC (sq_nonneg F)
    nlinarith only [hh])
  have hEsq : Real.exp (-C*F^2)^2 = Real.exp (-2*C*F^2) := by
    rw [pow_two,← Real.exp_add]; congr 1; ring
  have hell' : (ell:ℝ) ≤ a^4*r*Real.exp (-C*F^2)^2/(Real.log r)^8 := by rw [hEsq]; exact hell
  obtain ⟨hratio,hrec,_⟩ := hgroup a z F (Real.exp (-C*F^2)) ell ha ha₁ hzpos hFpos hFlog
    (Real.exp_pos _) hE₁ har (Nat.cast_nonneg _) hell'
  have hθup : (c₀/F)*z*Real.exp (-C*F^2) ≤ z/16 := by
    have hcdiv : c₀/F ≤ c₀ := by
      apply (div_le_iff₀ hFpos).mpr
      nlinarith only [hc₀,hF]
    have hh := mul_le_mul_of_nonneg_right hcdiv hzpos.le
    have hh' := mul_le_mul_of_nonneg_left hE₁ (show 0 ≤ (c₀/F)*z by positivity)
    have hh'' := mul_le_mul_of_nonneg_right hc₀small hzpos.le
    nlinarith only [hh,hh',hh'']
  have hθpos : 0 < c₀*z*Real.exp (-C*F^2)/F := by positivity
  have hellδ := (div_le_iff₀ hθpos).mp hratio
  have hellz : (ell:ℝ) ≤ δ*z := by
    have hh : c₀*z*Real.exp (-C*F^2)/F ≤ z := by
      have hid : c₀*z*Real.exp (-C*F^2)/F = (c₀/F)*z*Real.exp (-C*F^2) := by ring
      rw [hid]
      exact hθup.trans (by linarith only [hzpos])
    exact hellδ.trans (mul_le_mul_of_nonneg_left hh hδ.le)
  have hellsmall : (ell:ℝ) ≤ z/10000 := by
    have hh := mul_le_mul_of_nonneg_right hδ₁ hzpos.le
    nlinarith only [hellz,hh]
  let t : ℝ := ((ell-1:ℕ):ℝ)*Real.log 2
  let q : ℕ := ⌈4*H/((1/4:ℝ)*z)⌉₊+1
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have htell : t ≤ (ell:ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hlog₂₁ (Nat.cast_nonneg (ell-1) : (0:ℝ) ≤ (ell-1:ℕ))
    have hh' : ((ell-1:ℕ):ℝ) ≤ (ell:ℝ) := by exact_mod_cast Nat.sub_le ell 1
    dsimp [t]
    nlinarith only [hh,hh']
  have hmL : (m:ℝ)*Real.log 2 ≤ z/100000 := by
    have hh := mul_le_mul_of_nonneg_left hlog₂₁ (Nat.cast_nonneg m : (0:ℝ) ≤ m)
    nlinarith only [hh,hm']
  have hcost := source_exceptional_cutoff_cost H (1/4) (1/64) z (r*Real.log r/z) ell A δ
    hH (by norm_num) hzpos (by positivity) (Nat.cast_nonneg _) hA
    (by convert hHup using 1 <;> field_simp <;> ring) hrec
    ((div_le_iff₀ hzpos).mpr hellz) (by convert hδ₂ using 1 <;> ring)
  have hcost' : t*(q:ℝ) ≤ (1/64:ℝ)*z/4 :=
    (mul_le_mul_of_nonneg_right htell (Nat.cast_nonneg q)).trans hcost
  have hcut := source_exceptional_cutoff_decay H (1/4) (1/64) z t hH (by norm_num) hzpos (by norm_num)
    (htell.trans (by linarith only [hellsmall]))
  refine ⟨hθup,?_,?_,?_,ht₀,?_,?_,hcost',hcut⟩
  · nlinarith only [hmL,hB',hzpos]
  · push_cast
    nlinarith only [hmL,hB',hlog',hzpos]
  · push_cast
    nlinarith only [hmL,hB',hzpos]
  · linarith only [htell,hellsmall,hzbig]
  · linarith only [hzbig]
end BinaryAdjacencyRank
