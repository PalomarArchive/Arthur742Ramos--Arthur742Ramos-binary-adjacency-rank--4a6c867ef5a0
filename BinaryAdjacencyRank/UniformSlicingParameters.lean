module
public import BinaryAdjacencyRank.SourceSlicingDistanceRounding
public import BinaryAdjacencyRank.SourceSphereDecayBudget
public import BinaryAdjacencyRank.UniformSourceHalfMixing
public import BinaryAdjacencyRank.UniformSourceSlicingBudgets
public import BinaryAdjacencyRank.SourceColumnTailBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- A single distance constant and a scalar threshold supply all sphere,
integer-radius, half-group mixing, and column-selection hypotheses for
slicing, uniformly over the later code and deleted-coordinate choices. -/
theorem exists_uniform_source_slicing_parameters (C κ : ℝ) (hC : 0 < C) (hκ : 0 < κ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell s : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      (s : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      let D := ⌈3*(K+2)*((s : ℝ)+Real.log r)⌉₊
      let R := D/3
      2 ≤ m ∧ 0 < D ∧ (D : ℝ) ≤ 4*(K+2)*((s : ℝ)+Real.log r) ∧
      (D : ℝ) ≤ (m : ℝ)/24 ∧ (s : ℝ)*D ≤ (m : ℝ)/24 ∧ 2*R < D+1 ∧
      (∀ J : ℕ, (J : ℝ) ≤ (s : ℝ)*D → J ≤ m ∧ 2*R < m-J) ∧
      (∀ n s' : ℕ, n ≤ m → s' ≤ s →
        (2:ℝ)^s'*C*Real.sqrt n*Real.exp (-κ*R) ≤ 1/8 ∧
        (2:ℝ)^s'*C*Real.sqrt n*Real.exp (-κ*D) ≤ Real.exp (-40*Real.log r)) ∧
      0 < ell/2 ∧ 0 < ell-ell/2 ∧
      (∀ n : ℕ, n ≤ m →
        (2:ℝ)^n*(13/16:ℝ)^(ell/2) ≤ Real.exp (-40*Real.log r) ∧
        (2:ℝ)^n*(13/16:ℝ)^(ell-ell/2) ≤ Real.exp (-40*Real.log r)) ∧
      (ell : ℝ)*Real.exp (-40*Real.log r) ≤ 1 ∧
      (∀ n : ℕ, n ≤ m →
        (1+4*Real.exp (-40*Real.log r))*
          ((n : ℝ)*(2*Real.exp (-(4*Real.sqrt ((ell/2 : ℕ)*Real.log r))^2/(4*(ell/2 : ℕ))))+
          (n : ℝ)*(2*Real.exp (-(4*Real.sqrt ((ell-ell/2 : ℕ)*Real.log r))^2/(4*(ell-ell/2 : ℕ))))) < 1) := by
  obtain ⟨K,hK,hbudget⟩ := exists_source_sphere_distance_budget C κ 40 hC hκ (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [eventually_source_record_square_budget (1/(96*(K+2))) (by positivity),
    eventually_source_half_group_lengths,
    eventually_source_half_group_mixing (13/16) 40 (by norm_num) (by norm_num) (by norm_num),
    eventually_constant_power_margin 2 0 (49/100) (by norm_num),
    eventually_constant_power_margin 8 0 40 (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (3:ℝ)] with r hsquare hhalves hmix h2 h8 hL hr
  intro m ell s hmlo hmhi hell hellr hs
  dsimp only
  let D := ⌈3*(K+2)*((s : ℝ)+Real.log r)⌉₊
  let R := D/3
  have hrpos : 0 < r := by linarith only [hr]
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hmr : (m : ℝ) ≤ r := by
    apply hmhi.trans
    calc
      _ ≤ Real.exp (Real.log r) := Real.exp_le_exp.mpr (by nlinarith only [hL₀])
      _ = r := Real.exp_log hrpos
  have hm2 : 2 ≤ m := by
    norm_num only [zero_mul,Real.exp_zero,mul_one] at h2
    exact_mod_cast h2.trans hmlo
  have hsq := hsquare s m (Nat.cast_nonneg _) hs hmlo
  have hsq' : 4*(K+2)*((s : ℝ)+Real.log r)^2 ≤ (m : ℝ)/24 := by
    have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 4*(K+2) by positivity)
    convert hh using 1 <;> field_simp <;> ring
  obtain ⟨hD,hR,hDu,hDm,hsD,hRD,hJ⟩ := source_slicing_distance_rounding K s (Real.log r) m hK.le
    (Nat.cast_nonneg _) hL hm2 hsq'
  change 0 < D at hD
  have hε : Real.exp (-40*Real.log r) ≤ 1/8 := by
    norm_num only [zero_mul,Real.exp_zero,mul_one] at h8
    rw [show -40*Real.log r = -(40*Real.log r) by ring,Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8)).mpr h8
  have hεhalf : Real.exp (-40*Real.log r) ≤ 1/2 := hε.trans (by norm_num)
  obtain ⟨ha,haL,hbL⟩ := hhalves ell hell
  have hb : 0 < ell-ell/2 := by omega
  have hmixA := hmix m (ell/2) hmhi haL
  have hmixB := hmix m (ell-ell/2) hmhi hbL
  refine ⟨hm2,hD,hDu,hDm,hsD,hRD,hJ,?_,ha,hb,?_,?_,?_⟩
  · intro n s' hn hs'
    have hR' : K*((s' : ℝ)+Real.log r) ≤ ((R : ℝ)+1) := by
      have hh := mul_le_mul_of_nonneg_left (show (s' : ℝ)+Real.log r ≤ (s : ℝ)+Real.log r by
        have hh : (s' : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'
        linarith only [hh]) hK.le
      exact hh.trans (hR.trans (by linarith))
    have hD' : K*((s' : ℝ)+Real.log r) ≤ ((D : ℝ)+1) := by
      apply hR'.trans
      have hh : R ≤ D := Nat.div_le_self _ _
      exact_mod_cast Nat.add_le_add_right hh 1
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hnr : (n : ℝ) ≤ r := (by exact_mod_cast hn : (n : ℝ) ≤ m).trans hmr
    have hbr := hbudget r n ((R : ℝ)+1) s' hrpos hL hn₀ hnr hR'
    have hbd := hbudget r n ((D : ℝ)+1) s' hrpos hL hn₀ hnr hD'
    simp only [add_sub_cancel_right] at hbr hbd
    exact ⟨hbr.trans hε,hbd⟩
  · intro n hn
    have hh : (2:ℝ)^n ≤ (2:ℝ)^m := pow_le_pow_right₀ (by norm_num) hn
    exact ⟨(mul_le_mul_of_nonneg_right hh (by positivity)).trans hmixA,
      (mul_le_mul_of_nonneg_right hh (by positivity)).trans hmixB⟩
  · calc
      _ ≤ r*Real.exp (-40*Real.log r) := mul_le_mul_of_nonneg_right hellr (Real.exp_pos _).le
      _ = Real.exp (-39*Real.log r) := by
        conv_lhs => enter [1]; rw [← Real.exp_log hrpos]
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL₀])
  · intro n hn
    exact source_two_block_column_tail_budget r n (ell/2 : ℕ) (ell-ell/2 : ℕ) (Real.exp (-40*Real.log r))
      hr (Nat.cast_nonneg _) ((by exact_mod_cast hn : (n : ℝ) ≤ m).trans hmr)
      (by exact_mod_cast ha) (by exact_mod_cast hb) (Real.exp_pos _).le hεhalf
end BinaryAdjacencyRank
