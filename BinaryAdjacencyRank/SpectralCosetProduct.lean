module

public import BinaryAdjacencyRank.SpectralCosets
public import BinaryAdjacencyRank.MajorityFourierBound
public import BinaryAdjacencyRank.FourierMomentMonotonicity

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Quantitative majority-coset Fourier numerator bound. The coset relation
supplies the frequency split, and the unshifted moment hypotheses supply
Holder after frequency translation. -/
theorem spectral_coset_product_bound {I J B E : Type*} [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [DecidableEq E] (φ : B →ₗ[ZMod 2] E) (S : Finset E)
    (T : Submodule (ZMod 2) B) (hT : ∀ x, φ x ∈ S + S → x ∈ T)
    (v : B) (x : I → B) (y : J → B) (hx : ∀ i, x i - v ∈ T) (hy : ∀ j, y j - v ∉ T)
    (a : I → E → ℝ) (b : J → E → ℝ) (χ : E → ℝ) (δ M : ℝ) (hδ : 0 ≤ δ)
    (hχ : ∀ ξ, |χ ξ| ≤ 1) (hb : ∀ j ξ, |b j ξ| ≤ 1)
    (hasmall : ∀ i ξ, ξ ∉ S → |a i ξ| ≤ δ) (hbsmall : ∀ j ξ, ξ ∉ S → |b j ξ| ≤ δ)
    (hmoment : ∀ i, ∑ ξ : E, |a i ξ| ^ Fintype.card I ≤ M) :
    |∑ ξ : E, χ ξ * (∏ i, a i (ξ + φ (x i))) * (∏ j, b j (ξ + φ (y j)))| ≤
      M * δ ^ Fintype.card J + Fintype.card E * δ ^ Fintype.card I := by
  let G := Finset.univ.filter (fun ξ : E => ∃ i, ξ + φ (x i) ∈ S)
  apply majority_frequency_product_bound (fun i ξ => a i (ξ + φ (x i)))
    (fun j ξ => b j (ξ + φ (y j))) χ G δ M hδ hχ (fun j ξ => hb j _) _ _ _
  · intro ξ hξ j
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hξ).2
    apply hbsmall
    exact spectral_hit_excludes_other_coset φ S T hT ξ v (x i) (y j) (hx i) (hy j) hi
  · intro ξ hξ i
    apply hasmall
    intro hs
    exact hξ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, hs⟩⟩)
  · intro i
    simpa only [abs_moment_add_shift] using hmoment i

end BinaryAdjacencyRank
