module
public import BinaryAdjacencyRank.SourceDegreeTailBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source inverse-twentieth-power mean error contributes at most
one to every at-most-three-r neighborhood. -/
theorem source_degree_mean_error_le_one (r δ n : ℝ) (hr : 0 < r)
    (hL : 1 ≤ Real.log r) (hn : n ≤ 3*r) (hδ : 0 ≤ δ)
    (hδr : δ ≤ Real.exp (-20*Real.log r)) : n*δ ≤ 1 := by
  have hh := mul_le_mul hn hδr hδ (show 0 ≤ 3*r by positivity)
  have he : 3*r*Real.exp (-20*Real.log r)=3*Real.exp (-19*Real.log r) := by
    calc
      _ = 3*Real.exp (Real.log r)*Real.exp (-20*Real.log r) :=
        congrArg (fun x => 3*x*Real.exp (-20*Real.log r)) (Real.exp_log hr).symm
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring
  rw [he] at hh
  have habs := scalar_exponential_decay_absorption 3 19 0 (Real.log r) (by linarith only [hL])
  simp only [neg_zero,zero_mul,Real.exp_zero] at habs
  exact hh.trans habs

/-- Own-packet and own-group neighborhoods have the required sharp
square-root-in-block-size tail with the common logarithm of r. -/
theorem source_small_block_degree_tail_budget (r δ η : ℝ) (n : ℕ)
    (hr : 0 < r) (hL : 1 ≤ Real.log r) (hn : 0 < n) (hnr : (n:ℝ) ≤ 3*r)
    (hδ : 0 ≤ δ) (hδr : δ ≤ Real.exp (-20*Real.log r))
    (hη : η ≤ Real.exp (-20*Real.log r)) :
    8*Real.sqrt ((n:ℝ)*Real.log r)+(n:ℝ)*δ ≤ 9*Real.sqrt ((n:ℝ)*Real.log r) ∧
      2*(η+2*Real.exp (-(8*Real.sqrt ((n:ℝ)*Real.log r))^2/(4*(n:ℝ)))) ≤
        6*Real.exp (-10*Real.log r) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL₀ : 0 ≤ Real.log r := zero_le_one.trans hL
  have hroot : 1 ≤ Real.sqrt ((n:ℝ)*Real.log r) :=
    Real.one_le_sqrt.mpr (by nlinarith only [mul_le_mul hn₁ hL (by norm_num : (0:ℝ) ≤ 1) hnpos.le])
  have hmean := source_degree_mean_error_le_one r δ n hr hL hnr hδ hδr
  have hexp : -(8*Real.sqrt ((n:ℝ)*Real.log r))^2/(4*(n:ℝ)) = -16*Real.log r := by
    rw [mul_pow,Real.sq_sqrt (mul_nonneg hnpos.le hL₀)]
    field_simp
    ring
  rw [hexp]
  have hη' : η ≤ Real.exp (-10*Real.log r) := hη.trans (Real.exp_le_exp.mpr (by linarith only [hL₀]))
  have htail : Real.exp (-16*Real.log r) ≤ Real.exp (-10*Real.log r) :=
    Real.exp_le_exp.mpr (by linarith only [hL₀])
  exact ⟨by linarith only [hmean,hroot],by linarith only [hη',htail]⟩
end BinaryAdjacencyRank
