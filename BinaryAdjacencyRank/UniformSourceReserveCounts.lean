module
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The transfer, panel and calibration size inequalities imply one
uniform sublinear dimension bound for every source reserve role count. -/
theorem eventually_uniform_source_reserve_counts (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K) :
    ∀ᶠ r : ℝ in atTop, ∀ t M s b p h n u F : ℝ,
      0 ≤ t → 0 ≤ M → 0 ≤ s →
      t ≤ Real.exp ((55/100 : ℝ)*Real.log r) →
      M ≤ Real.exp ((56/100 : ℝ)*Real.log r) →
      s ≤ B*M*Real.sqrt t → b ≤ 32*M+2*t → r ≤ h →
      p ≤ 4*s^2/h+16*b+1 → u ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      n ≤ K*(2*s+2*b+p+u+1) →
      1 ≤ F → F^3 ≤ Real.log r →
      b ≤ Real.exp ((57/100 : ℝ)*Real.log r) ∧
      s ≤ Real.exp ((84/100 : ℝ)*Real.log r) ∧
      p ≤ Real.exp ((69/100 : ℝ)*Real.log r) ∧
      n ≤ Real.exp ((85/100 : ℝ)*Real.log r) ∧
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) := by
  filter_upwards [eventually_constant_power_margin 34 (56/100) (57/100) (by norm_num),
    eventually_constant_power_margin B (167/200) (84/100) (by norm_num),
    eventually_constant_power_margin 21 (68/100) (69/100) (by norm_num),
    eventually_constant_power_margin (7*K) (84/100) (85/100) (by norm_num),
    eventually_log_power_margin 1 (1/100) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop (2 : ℝ)] with r h34 hBpow h21 hKpow hpoly hL hr
  intro t M s b p h n u F ht₀ hM₀ hs₀ ht hM hs hb hh hp hu hn hF hcubic
  have hrpos : 0 < r := by linarith only [hr]
  have hL₀ : 0 ≤ Real.log r := by linarith only [hL]
  have hmono (x y : ℝ) (hxy : x ≤ y) : Real.exp (x*Real.log r) ≤ Real.exp (y*Real.log r) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hxy hL₀)
  have ht' := ht.trans (hmono (55/100) (56/100) (by norm_num))
  have hb' : b ≤ Real.exp ((57/100 : ℝ)*Real.log r) := by
    apply le_trans (b := 34*Real.exp ((56/100 : ℝ)*Real.log r)) ?_ h34
    nlinarith only [hb,hM,ht']
  have hsqrt : Real.sqrt t ≤ Real.exp ((55/200 : ℝ)*Real.log r) := by
    apply (Real.sqrt_le_left (Real.exp_pos _).le).mpr
    rw [← Real.exp_nat_mul]
    convert ht using 1 <;> congr 1 <;> ring
  have hMs := power_scale_product_bound r M (Real.sqrt t) (56/100) (55/200)
    hM₀ (Real.sqrt_nonneg _) hM hsqrt
  norm_num at hMs
  have hs' : s ≤ Real.exp ((84/100 : ℝ)*Real.log r) := by
    calc
      _ ≤ B*(M*Real.sqrt t) := by nlinarith only [hs]
      _ ≤ B*Real.exp ((167/200 : ℝ)*Real.log r) := mul_le_mul_of_nonneg_left hMs hB
      _ ≤ _ := hBpow
  have hs₂ : s^2 ≤ Real.exp ((168/100 : ℝ)*Real.log r) := by
    have hsq := pow_le_pow_left₀ hs₀ hs' 2
    rw [← Real.exp_nat_mul] at hsq
    convert hsq using 1 <;> congr 1 <;> ring
  have hdiv := power_scale_quotient_bound r (s^2) h (168/100) 1 hs₂
    (by simpa only [one_mul,Real.exp_log hrpos] using hh) (sq_nonneg s)
  norm_num at hdiv
  have hdiv' : s^2/h ≤ Real.exp ((68/100 : ℝ)*Real.log r) := by
    convert hdiv using 1 <;> norm_num
  have hb'' := hb'.trans (hmono (57/100) (68/100) (by norm_num))
  have hone : (1:ℝ) ≤ Real.exp ((68/100 : ℝ)*Real.log r) := Real.one_le_exp_iff.mpr (by positivity)
  have hpactual : p ≤ 4*(s^2/h)+16*b+1 := by convert hp using 1 <;> ring
  have hp' : p ≤ Real.exp ((69/100 : ℝ)*Real.log r) := by
    apply le_trans (b := 21*Real.exp ((68/100 : ℝ)*Real.log r)) ?_ h21
    linarith only [hpactual,hdiv',hb'',hone]
  have hb''' := hb'.trans (hmono (57/100) (84/100) (by norm_num))
  have hp'' := hp'.trans (hmono (69/100) (84/100) (by norm_num))
  have hu' := hu.trans (hmono (1/100) (84/100) (by norm_num))
  have hone' : (1:ℝ) ≤ Real.exp ((84/100 : ℝ)*Real.log r) := Real.one_le_exp_iff.mpr (by positivity)
  have hn' : n ≤ Real.exp ((85/100 : ℝ)*Real.log r) := by
    have hsum : 2*s+2*b+p+u+1 ≤ 7*Real.exp ((84/100 : ℝ)*Real.log r) := by
      linarith only [hs',hb''',hp'',hu',hone']
    calc
      _ ≤ K*(2*s+2*b+p+u+1) := hn
      _ ≤ K*(7*Real.exp ((84/100 : ℝ)*Real.log r)) := mul_le_mul_of_nonneg_left hsum hK
      _ ≤ _ := by nlinarith only [hKpow]
  have hF₂ : F^2 ≤ Real.log r := by
    have hh := mul_le_mul_of_nonneg_right hF (sq_nonneg F)
    nlinarith only [hh,hcubic]
  have hFpow : F^2 ≤ Real.exp ((1/100 : ℝ)*Real.log r) := hF₂.trans (by simpa only [pow_one] using hpoly)
  refine ⟨hb',hs',hp',hn',?_⟩
  calc
    _ ≤ Real.exp ((85/100 : ℝ)*Real.log r)*Real.exp ((1/100 : ℝ)*Real.log r) :=
      mul_le_mul hn' hFpow (sq_nonneg F) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end BinaryAdjacencyRank
