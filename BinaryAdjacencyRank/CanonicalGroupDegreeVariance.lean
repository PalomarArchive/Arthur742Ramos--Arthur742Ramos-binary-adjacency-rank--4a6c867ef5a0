module
public import BinaryAdjacencyRank.CanonicalSharedEdgeCovariance
public import BinaryAdjacencyRank.CanonicalDisjointEdgeCovariance
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Every actual main-role group has the sparse-covariance degree
variance bound in the one constructed canonical physical reference law. -/
theorem eventually_canonical_group_degree_variance (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ S : Finset (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)),
      (∑ x, canonicalReferenceLaw data x*((∑ p ∈ S, ((G.comap (fun p => (x p).val)).degree p:ℝ))-
        (∑ y, canonicalReferenceLaw data y*(∑ p ∈ S, ((G.comap (fun p => (y p).val)).degree p:ℝ))))^2) ≤
        2*(S.card:ℝ)*(scales.g*scales.m+scales.g*scales.ell:ℕ)+
          ((S.card:ℝ)*(scales.g*scales.m+scales.g*scales.ell:ℕ))^2*(1/r^6) := by
  filter_upwards [eventually_canonical_shared_edge_covariance c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ hκ,
    eventually_canonical_disjoint_edge_covariance c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_uniform_canonical_reference_law c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ]
    with r hshared hdisjoint href
  intro N instN G F scales pattern data hrank hreg S
  classical
  have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
    dsimp only [canonicalReferenceLaw]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · exact le_refl 0
  have hh := finite_random_group_degree_variance_of_distinct_blocks (canonicalReferenceLaw data) hν
    (href N G F scales pattern data hrank).2.1 (fun x => G.comap (fun p => (x p).val)) S (1/r^6)
    (div_nonneg (by norm_num) (pow_nonneg scales.r_pos.le _))
    (fun a b c hab hac hbc => hshared N G F scales pattern data hrank hreg a b c hab hac hbc)
    (fun a b c d hab hac had hbc hbd hcd => hdisjoint N G F scales pattern data hrank a b c d hab hac had hbc hbd hcd)
  simpa only [Fintype.card_sum,Fintype.card_fin] using hh
end BinaryAdjacencyRank
