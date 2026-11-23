module
public import BinaryAdjacencyRank.PanelDenominations
public import Mathlib.Data.Nat.Log
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source top dyadic panel side length exists with the literal
one-sixteenth and one-eighth controller bounds. -/
theorem exists_source_panel_top_scale (t : ℕ) (ht : 8 ≤ t) :
    ∃ k : ℕ, (t:ℝ)/16 ≤ (2:ℝ)^k ∧ (2:ℝ)^k ≤ (t:ℝ)/8 := by
  let k := Nat.log 2 (t/8)
  have hdiv : t/8 ≠ 0 := by omega
  have hlo := Nat.pow_log_le_self 2 hdiv
  have hup := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (t/8)
  rw [pow_succ] at hup
  have hl : 8*2^k ≤ t := by change 2^k ≤ t/8 at hlo; omega
  have hu : t ≤ 16*2^k := by change t/8 < 2^k*2 at hup; omega
  refine ⟨k,?_,?_⟩
  · have hh : (t:ℝ) ≤ 16*(2:ℝ)^k := by exact_mod_cast hu
    linarith only [hh]
  · have hh : 8*(2:ℝ)^k ≤ (t:ℝ) := by exact_mod_cast hl
    linarith only [hh]

/-- The literal top-panel ceiling has sufficient total capacity, and
a quantitative upper bound on the number of panel pairs. -/
theorem source_top_panel_capacity (t M k : ℕ) (ht : 0 < t)
    (hL : (t:ℝ)/16 ≤ (2:ℝ)^k) :
    let m := ⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊
    t*M ≤ 2*(m*2^(2*k)) ∧ (m:ℝ) ≤ 128*(M:ℝ)/t+1 := by
  dsimp only
  let L : ℝ := (2:ℝ)^k
  let m := ⌈(t:ℝ)*M/(2*L^2)⌉₊
  change t*M ≤ 2*(m*2^(2*k)) ∧ (m:ℝ) ≤ 128*(M:ℝ)/t+1
  have htpos : (0:ℝ) < t := by exact_mod_cast ht
  have hLpos : 0 < L := by dsimp [L]; positivity
  have h₁ : (t:ℝ)*M/(2*L^2) ≤ (m:ℝ) := Nat.le_ceil _
  have h₂ : (m:ℝ) < (t:ℝ)*M/(2*L^2)+1 := Nat.ceil_lt_add_one (by positivity)
  have hcap := (div_le_iff₀ (by positivity : 0 < 2*L^2)).mp h₁
  have hp : L^2 = (2:ℝ)^(2*k) := by dsimp [L]; rw [← pow_mul]; congr 1; omega
  have hrealcap : (t:ℝ)*M ≤ 2*((m:ℝ)*(2:ℝ)^(2*k)) := by rw [← hp]; nlinarith only [hcap]
  have hratio : (t:ℝ)*M/(2*L^2) ≤ 128*(M:ℝ)/t := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2*L^2) htpos).mpr
    have hs : (t:ℝ)^2 ≤ 256*L^2 := by
      change (t:ℝ)/16 ≤ L at hL
      have hh := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (t:ℝ)/16) hL 2
      nlinarith only [hh]
    have hh := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    nlinarith only [hh]
  exact ⟨by exact_mod_cast hrealcap,by linarith only [h₂,hratio]⟩

/-- Large source controller counts make the number of panel pairs fit
inside the integer defect budget before any target is specified. -/
theorem source_panel_pair_budget (t M k : ℕ) (ht : 512 ≤ t)
    (hM : 4*(2*k+1) ≤ M) (hL : (t:ℝ)/16 ≤ (2:ℝ)^k) :
    2*k+⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊ ≤ M := by
  have htpos : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hsize := (source_top_panel_capacity t M k (by omega) hL).2
  have hratio : 128*(M:ℝ)/t ≤ (M:ℝ)/4 := by
    apply (div_le_iff₀ htpos).mpr
    have ht' : (512:ℝ) ≤ t := by exact_mod_cast ht
    have hh := mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    nlinarith only [hh]
  have hM' : 4*(2*(k:ℝ)+1) ≤ M := by exact_mod_cast hM
  have hfinal : 2*(k:ℝ)+(⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊:ℝ) ≤ M := by
    linarith only [hsize,hratio,hM',(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
  exact_mod_cast hfinal
end BinaryAdjacencyRank
