module
public import BinaryAdjacencyRank.FiniteBlockFrames
public import BinaryAdjacencyRank.UniformCanonicalConcreteDegreeTails
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- Actual reference degrees into arbitrary finite physical role sets,
including empty sets, obey the concrete source tails. -/
theorem eventually_canonical_finite_set_degree_tails (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (p : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))
      (S : Finset (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))), p ∉ S →
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-(1+S.card) →
      (S.card:ℝ) ≤ 3*r →
      let deviation := fun x : canonicalReferenceConfigurations data =>
        |(∑ q ∈ S, if G.Adj (x p).val (x q).val then (1:ℝ) else 0)-(S.card:ℝ)/2|
      (∑ x, if 17*Real.sqrt (r*Real.log r) < deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-20*Real.log r) ∧
      (∑ x, if 9*Real.sqrt ((S.card:ℝ)*Real.log r) < deviation x then canonicalReferenceLaw data x else 0) ≤
        6*Real.exp (-10*Real.log r) := by
  filter_upwards [eventually_uniform_canonical_concrete_degree_tails c₀ C₁ b κ
    hc₀ hc₀small hC₁ hb hbτ hκ] with r htail
  intro N instN G F scales pattern data hrank hreg p S hp hcomp hcard
  classical
  dsimp only
  by_cases hS : S.Nonempty
  · letI : Nonempty S := hS.to_subtype
    obtain ⟨e,he₀,he⟩ := exists_finite_star_embedding p S hp
    have hcount : Fintype.card (Unit ⊕ S)=1+S.card := by simp
    have hh := htail N G F scales pattern data hrank hreg e (by rwa [hcount])
      (by simpa only [Fintype.card_coe] using hcard)
    have hdev (x : canonicalReferenceConfigurations data) :
        |(∑ i : S, if G.Adj (x (e (.inl ()))).val (x (e (.inr i))).val then (1:ℝ) else 0)-
          (S.card:ℝ)/2|=
        |(∑ q ∈ S, if G.Adj (x p).val (x q).val then (1:ℝ) else 0)-(S.card:ℝ)/2| := by
      congr 2
      calc
        _ = ∑ i : S, if G.Adj (x p).val (x i.val).val then (1:ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [he₀,he]
        _ = _ := by
          convert Finset.sum_coe_sort S (fun q => if G.Adj (x p).val (x q).val then (1:ℝ) else 0) using 1 <;> congr!
    simp only [Fintype.card_coe] at hh
    have hν (x : canonicalReferenceConfigurations data) : 0 ≤ canonicalReferenceLaw data x := by
      dsimp only [canonicalReferenceLaw]
      split_ifs
      · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
      · exact le_refl 0
    constructor
    · apply le_trans ?_ hh.1
      apply Finset.sum_le_sum
      intro x _
      rw [hdev]
      split_ifs <;> first | rfl | exact hν x | linarith
    · apply le_trans ?_ hh.2
      apply Finset.sum_le_sum
      intro x _
      rw [hdev]
      split_ifs <;> first | rfl | exact hν x | linarith
  · have hSe : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    subst S
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_div,sub_zero,abs_zero,
      zero_mul,Real.sqrt_zero,mul_zero,lt_self_iff_false,ite_false,Finset.sum_const_zero]
    have hpos : ¬17*Real.sqrt (r*Real.log r)<0 := not_lt_of_ge (by positivity)
    simp only [hpos,ite_false,Finset.sum_const_zero]
    constructor <;> positivity
end BinaryAdjacencyRank
