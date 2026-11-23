module
public import BinaryAdjacencyRank.UniformCanonicalMainDegreeTails
public import BinaryAdjacencyRank.CanonicalPhysicalReserveDegrees
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The calibrated ordinary degrees in the actual main-plus-baseline
reserve graph have the stated source tail, with all reserve loads internal. -/
theorem eventually_uniform_canonical_ordinary_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ o : Fin (scales.g*scales.ell),
      (∑ x : canonicalReferenceConfigurations data, if 20*Real.sqrt (r*Real.log r) ≤
        |((G.comap (Sum.elim (fun p => (x p).val)
          (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ)-
            pattern.target| then canonicalReferenceLaw data x else 0) ≤
        12*Real.exp (-10*Real.log r) := by
  filter_upwards [eventually_uniform_canonical_main_degree_tails c₀ C₁ b κ
    hc₀ hc₀small hC₁ hb hbτ hκ] with r hmain
  intro N instN G F scales pattern data hrank hreg o
  classical
  let q : ℝ := (pattern.H.comap (Sum.map id pattern.baseline)).degree (.inl (.inr o))
  have hcal : |((((scales.g*scales.m+scales.g*scales.ell:ℕ):ℝ)-1)/2+q-pattern.target)| ≤ 3 := by
    have hh := pattern.ordinary_calibration o
    convert hh using 1 <;> congr 1 <;> push_cast <;> ring
  have ht := hmain N G F scales pattern data hrank hreg (.inr o) q pattern.target hcal
  convert ht using 1
  apply Finset.sum_congr rfl
  intro x _
  have hd := (canonical_physical_reserve_degree_decomposition G pattern data x pattern.baseline).2 (.inr o)
  rw [hd,Nat.cast_add]
end BinaryAdjacencyRank
