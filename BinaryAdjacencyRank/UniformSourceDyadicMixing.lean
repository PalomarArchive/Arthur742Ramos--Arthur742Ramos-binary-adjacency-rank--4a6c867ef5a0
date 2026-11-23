module
public import BinaryAdjacencyRank.SourceEnergyScaling
public import BinaryAdjacencyRank.UniformSourceRowSumBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Actual binary convolution laws obey the uniform source row-sum
mixing-length budget at a literal dyadic scale below sqrt(r). -/
theorem eventually_source_dyadic_row_mixing {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V] [FiniteDimensional (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)]
    (c C b K ε : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (hK : 0 < K) (hε : 0 < ε)
    (hb : 3*b ≤ (c/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (F a z ell n b₀ : ℝ) (μ : V → ℝ),
      1 ≤ F → F^3 ≤ Real.log r → 0 < a → 0 < z → 0 ≤ n → 0 ≤ b₀ → b₀ ≤ n+2 →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ ell →
      n*F^2 ≤ Real.exp ((86/100 : ℝ)*Real.log r) →
      a^4*r*Real.exp (-2*C*F^2)/(Real.log r)^8/2 ≤ ell →
      z ≤ K*a*r → (1/10 : ℝ)*Real.exp (-(b/F)*Real.log r) ≤ a →
      2*C*F^2 ≤ (c/240000)*Real.log r/(4*F) →
      (∀ x, 0 ≤ μ x) → (∑ x, μ x) = 1 →
      Real.log (Fintype.card V : ℝ) ≤ z*F →
      (∀ (H : Submodule (ZMod 2) V) (x : V),
        (∑ y : V, if y-x ∈ H then μ y else 0) ≤
          Real.exp (b₀-(c/F)*(Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) H : ℕ))) →
      ∃ k : ℕ, (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
        Real.sqrt r+
          (Real.log ((Fintype.card V : ℝ)*∑ x : V, countingConvolutionPower μ (2^k) x^2)+Real.log r)/(c/F) ≤ ε*ell := by
  let A := Real.exp 1/c+120002/c^2+1/c
  have hA : 0 < A := (source_energy_prefactor_bounds c hc).1
  have hτ : 0 < c/240000 := by positivity
  filter_upwards [eventually_uniform_source_row_sum_budget C (c/240000) b K A c ε
    hτ hK hA hε hb,eventually_ge_atTop (1:ℝ)] with r hrow hr
  intro F a z ell n b₀ μ hF hcube ha hz hn hb₀ hbn hell hnF hgroup hzupper halower hquad
    hμ hmass hdim hcoset
  obtain ⟨k,hlo,hup,henergy⟩ := exists_source_dyadic_energy μ hμ hmass c F z n b₀ r
    hc hc₁ hF hz.le hn hb₀ hbn hr hdim hcoset
  exact ⟨k,hlo,hup,hrow F a z ell n _ hF hcube ha hz hell hnF hgroup hzupper halower hquad henergy⟩
end BinaryAdjacencyRank
