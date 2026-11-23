module
public import BinaryAdjacencyRank.DyadicScaleEnergy
public import BinaryAdjacencyRank.SourceEnergyScaling
public import BinaryAdjacencyRank.UniformSourceRowSumBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- A common literal dyadic scale and energy bound work simultaneously
for every later trace-cell law, frequency type and permitted conditioning
cost. The scalar threshold precedes all those laws and types. -/
theorem eventually_source_common_trace_moment_budget (c C b K ε : ℝ)
    (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hb : 3*b ≤ (c/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ F a z ell n : ℝ,
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 ≤ n →
      Real.exp ((97/100:ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100:ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10:ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ (c/240000)*Real.log r/(4*F) →
      ∃ k : ℕ, ∃ E : ℝ, 0 ≤ E ∧ (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
        Real.sqrt r+(E+Real.log r)/(c/F) ≤ ε*ell ∧
        ∀ b₀ d : ℝ, b₀ ≤ n+2 → 0 ≤ d → d ≤ z*F →
        ∀ {P Ξ : Type*} [Fintype Ξ] (A : P → Ξ → ℝ),
          (∀ p (j : ℕ), (∑ ξ : Ξ, |A p ξ|^(2*2^j)) ≤
            Real.exp (Real.exp (-(c/F)*j/120000)*d+(b₀+120000)/(c/F))) →
          ∀ p, (∑ ξ : Ξ, |A p ξ|^(2*2^k)) ≤ Real.exp E := by
  let B := Real.exp 1/c+120002/c^2+1/c
  obtain ⟨hB,hBexp,hBconst,hBgap⟩ := source_energy_prefactor_bounds c hc
  have hτ : 0 < c/240000 := by positivity
  filter_upwards [eventually_uniform_source_row_sum_budget C (c/240000) b K B c ε
    hτ hK hB hε hb,eventually_ge_atTop (1:ℝ)] with r hbudget hr
  intro F a z ell n hF hcube ha hz hn hell hnF hgroup hzupper halower hquad
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < c/F := div_pos hc hFpos
  have hlam₁ : c/F ≤ 1 := (div_le_one hFpos).mpr (hc₁.trans hF)
  obtain ⟨k,hlo,hup,hlog⟩ := exists_dyadic_square_scale r hr
  let E : ℝ := Real.exp 1*(z*F)*Real.exp (-(c/F)*Real.log r/240000)+(n+120002)/(c/F)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hscale := source_dyadic_energy_scaling c F z n (n+2) (Real.log r) E B hc hF hz.le hn
    (Real.log_nonneg hr) (le_refl _) hB.le hBexp hBconst hBgap
    (by dsimp [E]; ring_nf; rfl)
  have hrow := hbudget F a z ell n E hF hcube ha hz hell hnF hgroup hzupper halower hquad hscale
  refine ⟨k,E,hE,hlo,hup,hrow,?_⟩
  intro b₀ d hb₀ hd hdmax P Ξ instΞ A hmoment p
  have hdecay := dyadic_decay_log_scale (c/F) r k hlam.le hlam₁ hlog
  have hfirst := mul_le_mul hdecay hdmax hd (by positivity : 0 ≤ Real.exp 1*Real.exp (-(c/F)*Real.log r/240000))
  have hsecond := div_le_div_of_nonneg_right (show b₀+120000 ≤ n+120002 by linarith only [hb₀]) hlam.le
  apply (hmoment p k).trans
  apply Real.exp_le_exp.mpr
  dsimp only [E]
  nlinarith only [hfirst,hsecond]
end BinaryAdjacencyRank
