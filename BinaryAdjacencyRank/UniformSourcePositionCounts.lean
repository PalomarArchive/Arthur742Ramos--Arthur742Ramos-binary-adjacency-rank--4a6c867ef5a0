module
public import BinaryAdjacencyRank.UniformSourceGroups
public import BinaryAdjacencyRank.PowerScaleComparison
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- The source floors, positive even rounding and correction ceiling
produce the stated positions with one threshold before F and density a. -/
theorem eventually_uniform_source_position_counts (C b : ℝ) (hC : 0 ≤ C)
    (hb : b ≤ 1/10000) :
    ∀ᶠ r : ℝ in atTop, ∀ F a : ℝ, 1 ≤ F → F^3 ≤ Real.log r →
      (1/10 : ℝ)*Real.exp (-b*Real.log r) ≤ a → a ≤ 1/10 →
      let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
      let g := ⌊2*r/(ell : ℝ)⌋₊
      ∃ m : ℕ, 0 < ell ∧ 0 < g ∧ 0 < m ∧ Even m ∧
        |(m : ℝ)-Real.sqrt r*(Real.log r)^6| ≤ 1 ∧
        Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) ∧
        (ell : ℝ) ≤ r/100 ∧ r < ((g*ell : ℕ) : ℝ) ∧ ((g*ell : ℕ) : ℝ) ≤ 2*r ∧
        (g : ℝ) ≤ Real.exp ((4/100 : ℝ)*Real.log r) ∧
        Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) ∧
        (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) ∧
        ((g*m : ℕ) : ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) ∧
        ((⌈((g*m : ℕ) : ℝ)*(Real.log r)^2⌉₊ : ℕ) : ℝ) ≤
          Real.exp ((56/100 : ℝ)*Real.log r) := by
  have hlog := Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [eventually_uniform_source_groups C b hC hb,
    eventually_uniform_source_packet_bounds,
    eventually_constant_power_margin 2 (3/100) (4/100) (by norm_num),
    eventually_constant_power_margin 2 0 (1/200) (by norm_num),
    eventually_log_power_margin 2 (1/200) (by norm_num),hlog,
    eventually_ge_atTop (2 : ℝ)] with r hgroup hpacket htwo htwo' hpoly hlog hr
  intro F a hF hcubic ha ha₁
  dsimp only
  let ell := ⌊a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8⌋₊
  let g := ⌊2*r/(ell : ℝ)⌋₊
  obtain ⟨hell,helllo,hellup⟩ := hgroup F a hF hcubic ha ha₁
  change 0 < ell at hell
  change Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) at helllo
  change (ell : ℝ) ≤ r/100 at hellup
  have hrpos : 0 < r := by linarith only [hr]
  have hsmall : (ell : ℝ) < r := by linarith only [hellup,hrpos]
  obtain ⟨hg,hhlo,_,hhup,hgu⟩ := source_position_floor_bounds r ell hell hsmall
  change (g : ℝ) ≤ 2*r/(ell : ℝ) at hgu
  obtain ⟨m,hm,heven,hround,hmlo,hmup⟩ := hpacket
  have hgR : (g : ℝ) ≤ Real.exp ((4/100 : ℝ)*Real.log r) := by
    have hquot := power_scale_quotient_bound r r ell 1 (97/100)
      (by rw [one_mul,Real.exp_log hrpos]) helllo hrpos.le
    norm_num at hquot
    calc
      _ ≤ 2*(r/(ell : ℝ)) := by simpa only [div_eq_mul_inv,mul_assoc] using hgu
      _ ≤ 2*Real.exp ((3/100 : ℝ)*Real.log r) := mul_le_mul_of_nonneg_left hquot (by norm_num)
      _ ≤ _ := htwo
  have ht : ((g*m : ℕ) : ℝ) ≤ Real.exp ((55/100 : ℝ)*Real.log r) := by
    have hh := power_scale_product_bound r g m (4/100) (51/100) (by positivity) (by positivity) hgR hmup
    norm_num at hh
    convert hh using 1 <;> norm_num
  have hprod₁ : 1 ≤ ((g*m : ℕ) : ℝ)*(Real.log r)^2 := by
    have hgm : (1 : ℝ) ≤ (g*m : ℕ) := by exact_mod_cast Nat.succ_le_of_lt (Nat.mul_pos hg hm)
    have hL₂ := one_le_pow₀ hlog (n := 2)
    nlinarith only [hgm,hL₂]
  have hceil := (source_correction_ceil_bounds _ hprod₁).2
  have hM : ((⌈((g*m : ℕ) : ℝ)*(Real.log r)^2⌉₊ : ℕ) : ℝ) ≤
      Real.exp ((56/100 : ℝ)*Real.log r) := by
    have htw : (2 : ℝ) ≤ Real.exp ((1/200 : ℝ)*Real.log r) := by simpa using htwo'
    have hp := power_scale_product_bound r (g*m : ℕ) ((Real.log r)^2) (55/100) (1/200)
      (by positivity) (sq_nonneg _) ht hpoly
    norm_num at hp
    have hp' : ((g*m : ℕ) : ℝ)*(Real.log r)^2 ≤ Real.exp ((111/200 : ℝ)*Real.log r) := by
      simpa only [Nat.cast_mul] using hp
    calc
      _ ≤ 2*(((g*m : ℕ) : ℝ)*(Real.log r)^2) := hceil
      _ ≤ Real.exp ((1/200 : ℝ)*Real.log r)*Real.exp ((111/200 : ℝ)*Real.log r) :=
        mul_le_mul htw hp' (by positivity) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨m,hell,hg,hm,heven,hround,helllo,hellup,?_,?_,hgR,hmlo,hmup,ht,hM⟩
  · simpa only [Nat.cast_mul] using hhlo
  · simpa only [Nat.cast_mul] using hhup
end BinaryAdjacencyRank
