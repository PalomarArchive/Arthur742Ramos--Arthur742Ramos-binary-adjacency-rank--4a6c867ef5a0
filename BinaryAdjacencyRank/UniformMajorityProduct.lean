module
public import BinaryAdjacencyRank.SpectralCosetProduct
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Partition a product into the actual majority and minority coordinates. -/
theorem finite_predicate_partition_product {I M : Type*} [Fintype I] [DecidableEq I]
    [CommMonoid M] (P : I → Prop) [DecidablePred P] (f : I → M) :
    (∏ i : I, f i) = (∏ i : {i : I // P i}, f i.val)*(∏ i : {i : I // ¬P i}, f i.val) := by
  let e : {i : I // P i} ⊕ {i : I // ¬P i} ≃ I := Equiv.sumCompl P
  have hh := Equiv.prod_comp e f
  rw [Fintype.prod_sum_type] at hh
  exact hh.symm

/-- The spectral majority estimate on the whole physical row index set,
using a single uniform high-moment exponent and one common residual error. -/
theorem uniform_spectral_majority_product_bound {I B E : Type*}
    [Fintype I] [DecidableEq I] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [DecidableEq E]
    (φ : B →ₗ[ZMod 2] E) (S : Finset E) (T : Submodule (ZMod 2) B)
    (hT : ∀ v, φ v ∈ S+S → v ∈ T) (ψ : I → B) (v : B)
    (hmajor : Fintype.card I/2 < (Finset.univ.filter (fun i => ψ i-v ∈ T)).card)
    (a : I → E → ℝ) (χ : E → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (ha : ∀ i ξ, |a i ξ| ≤ 1)
    (hsmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : E, |a i ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M) :
    |∑ ξ : E, χ ξ * ∏ i, a i (ξ+φ (ψ i))| ≤
      M*δ^(Finset.univ.filter (fun i => ψ i-v ∉ T)).card+
        Fintype.card E*δ^(Fintype.card I-Fintype.card I/2) := by
  classical
  let P : I → Prop := fun i => ψ i-v ∈ T
  let A := {i : I // P i}
  let B' := {i : I // ¬P i}
  have hcardA : Fintype.card A = (Finset.univ.filter (fun i => ψ i-v ∈ T)).card := by
    simp only [A,P,Fintype.card_subtype]
  have hcardB : Fintype.card B' = (Finset.univ.filter (fun i => ψ i-v ∉ T)).card := by
    simp only [B',P,Fintype.card_subtype]
  have hAlarge : Fintype.card I-Fintype.card I/2 ≤ Fintype.card A := by rw [hcardA]; omega
  letI : Nonempty A := Fintype.card_pos_iff.mp (by rw [hcardA]; omega)
  have hm (i : A) : (∑ ξ : E, |a i.val ξ|^Fintype.card A) ≤ M :=
    (abs_moment_antitone (a i.val) (ha i.val) _ _ hAlarge).trans (hmoment i.val)
  have hh := spectral_coset_product_bound φ S T hT v (fun i : A => ψ i.val) (fun i : B' => ψ i.val)
    (fun i => i.property) (fun i => i.property)
    (fun i : A => a i.val) (fun i : B' => a i.val) χ δ M hδ hχ
    (fun i ξ => ha i.val ξ) (fun i ξ => hsmall i.val ξ) (fun i ξ => hsmall i.val ξ) hm
  have hprod (ξ : E) : (∏ i : I, a i (ξ+φ (ψ i))) =
      (∏ i : A, a i.val (ξ+φ (ψ i.val)))*(∏ i : B', a i.val (ξ+φ (ψ i.val))) :=
    finite_predicate_partition_product P (fun i => a i (ξ+φ (ψ i)))
  have he : (∑ ξ : E, χ ξ * ∏ i, a i (ξ+φ (ψ i))) =
      ∑ ξ : E, χ ξ*(∏ i : A, a i.val (ξ+φ (ψ i.val)))*(∏ i : B', a i.val (ξ+φ (ψ i.val))) := by
    apply Finset.sum_congr rfl
    intro ξ _
    rw [hprod]
    ring
  have hbound := hh
  rw [← he,hcardB] at hbound
  have hp := pow_le_pow_of_le_one hδ hδ₁ hAlarge
  exact hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity)))
end BinaryAdjacencyRank
