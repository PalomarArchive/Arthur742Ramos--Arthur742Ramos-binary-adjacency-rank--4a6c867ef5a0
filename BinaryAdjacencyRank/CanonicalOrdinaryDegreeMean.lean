module
public import BinaryAdjacencyRank.CanonicalEdgeMean
public import BinaryAdjacencyRank.FiniteGraphDegreeMean
public import BinaryAdjacencyRank.CanonicalPhysicalReserveDegrees
public import BinaryAdjacencyRank.ReplacementErrorBudget
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Each actual baseline ordinary degree has expected defect at most
four from the calibrated even target, uniformly in the source regime. -/
theorem eventually_canonical_ordinary_degree_mean (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ o : Fin (scales.g*scales.ell),
      |(∑ x, canonicalReferenceLaw data x*
        ((G.comap (Sum.elim (fun p => (x p).val)
          (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ))-
            pattern.target| ≤ 4 := by
  filter_upwards [eventually_canonical_edge_mean c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ]
    with r hedge href
  intro N instN G F scales pattern data hrank hreg o
  classical
  let Main := Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)
  let ν := canonicalReferenceLaw data
  have hmass : ∑ x, ν x=1 := (href N G F scales pattern data hrank).2.1
  have hmain := finite_graph_degree_mean_error ν (fun x => G.comap (fun p => (x p).val))
    (6*Real.exp (-20*Real.log r))
    (fun a b hab => hedge N G F scales pattern data hrank hreg a b hab) (.inr o)
  have hn : (Fintype.card Main:ℝ) ≤ 3*r := by
    simpa only [Main,Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,add_comm] using scales.full_main_upper
  have hsmall : ((Fintype.card Main:ℝ)-1)*(6*Real.exp (-20*Real.log r)) ≤ 1 := by
    have hh : ((Fintype.card Main:ℝ)-1)*(6*Real.exp (-20*Real.log r)) ≤
        18*r*Real.exp (-20*Real.log r) := by
      nlinarith only [mul_le_mul_of_nonneg_right hn (Real.exp_pos (-20*Real.log r)).le,Real.exp_pos (-20*Real.log r)]
    have he : 18*r*Real.exp (-20*Real.log r)=18*Real.exp (-19*Real.log r) := by
      calc
        _ = 18*Real.exp (Real.log r)*Real.exp (-20*Real.log r) :=
          congrArg (fun x => 18*x*Real.exp (-20*Real.log r)) (Real.exp_log scales.r_pos).symm
        _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 1; ring
    rw [he] at hh
    have hbound := scalar_exponential_decay_absorption 18 19 0 (Real.log r) (by linarith only [scales.log_r_ge_one])
    simpa only [neg_zero,zero_mul,Real.exp_zero] using hh.trans hbound
  have hm : |(∑ x, ν x*((G.comap (fun p => (x p).val)).degree (.inr o):ℝ))-
      ((Fintype.card Main:ℝ)-1)/2| ≤ 1 := hmain.trans hsmall
  let q : ℝ := (pattern.H.comap (Sum.map id pattern.baseline)).degree (.inl (.inr o))
  have he (x : canonicalReferenceConfigurations data) :
      ((G.comap (Sum.elim (fun p => (x p).val)
        (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ)=
        ((G.comap (fun p => (x p).val)).degree (.inr o):ℝ)+q := by
    have hh := (canonical_physical_reserve_degree_decomposition G pattern data x pattern.baseline).2 (.inr o)
    rw [hh,Nat.cast_add]
  have heE : (∑ x, ν x*((G.comap (Sum.elim (fun p => (x p).val)
      (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o)):ℝ))=
        (∑ x, ν x*((G.comap (fun p => (x p).val)).degree (.inr o):ℝ))+q := by
    simp_rw [he,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hmass,one_mul]
  have hcal : |((Fintype.card Main:ℝ)-1)/2+q-pattern.target| ≤ 3 := by
    have hh := pattern.ordinary_calibration o
    convert hh using 1 <;> congr 1 <;> simp only [Main,Fintype.card_sum,Fintype.card_fin,Nat.cast_add] <;> ring
  change |(∑ x, ν x*_)-(pattern.target:ℝ)| ≤ 4
  rw [heE]
  have hh := abs_add_le
    ((∑ x, ν x*((G.comap (fun p => (x p).val)).degree (.inr o):ℝ))-((Fintype.card Main:ℝ)-1)/2)
    (((Fintype.card Main:ℝ)-1)/2+q-pattern.target)
  have heq : ((∑ x, ν x*((G.comap (fun p => (x p).val)).degree (.inr o):ℝ))-((Fintype.card Main:ℝ)-1)/2)+
    (((Fintype.card Main:ℝ)-1)/2+q-pattern.target)=
      (∑ x, ν x*((G.comap (fun p => (x p).val)).degree (.inr o):ℝ))+q-pattern.target := by ring
  rw [heq] at hh
  exact hh.trans (by linarith only [hm,hcal])
end BinaryAdjacencyRank
