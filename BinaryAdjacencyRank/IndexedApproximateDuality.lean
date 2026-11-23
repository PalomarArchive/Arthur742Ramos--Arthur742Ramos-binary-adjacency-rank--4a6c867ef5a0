module

public import BinaryAdjacencyRank.ApproximateDualityGlobal
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Approximate duality for uniformly sampled physical positions with arbitrary
repeated label values. Lift each position to its own coordinate vector in a
free binary module. Only the row ambient cardinality enters the iteration, so
this lift keeps all quantitative losses unchanged. -/
theorem approximate_duality_indexed {E F V : Type*} [Fintype V] [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2) (A : Finset E) (f : V → F) (I : Finset V)
    (hA : A.Nonempty) (hI : I.Nonempty) (n : ℕ) (hambient : Fintype.card E ≤ 2 ^ n)
    (η : ℝ) (hη₀ : 0 < η) (hη₁ : η ≤ 1)
    (hbias : η * A.card * I.card ≤ |∑ a ∈ A, ∑ v ∈ I, binarySign (B a (f v))|)
    (K : ℝ) (hK : 0 < K) (t : ℕ) (hpower : (Fintype.card E : ℝ) < K ^ t) :
    ∃ (A' : Finset E) (I' : Finset V), A' ⊆ A ∧ I' ⊆ I ∧
      A'.Nonempty ∧ I'.Nonempty ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       (η / 2 * (1 / (128 * Q * R ^ (12 : ℕ)))) *
         ((η / 4) ^ (2 ^ (t + 1)) / (n + 1 : ℝ) ^ t) * A.card ≤ (A'.card : ℝ)) ∧
      (let Q := ((n + 1 : ℝ) / dualityBiasThreshold (η / 2) t) ^ 2 * K
       let R := 2 ^ (14 : ℕ) * Q ^ (6 : ℕ)
       dualityBiasThreshold (η / 2) t ^ 2 * I.card / (4 * R ^ (12 : ℕ)) ≤
         (2 ^ t : ℝ) * I'.card) ∧
      ∃ c : ZMod 2, ∀ x ∈ A', ∀ v ∈ I', B x (f v) = c := by
  let unit : V → (V → ZMod 2) := fun v => Pi.single v 1
  have hunit : Function.Injective unit := by
    intro v w h
    by_contra hne
    have hcoord := congrArg (fun z : V → ZMod 2 => z v) h
    have hnonzero : (1 : ZMod 2) ≠ 0 := by decide
    apply hnonzero
    simp [unit, Pi.single_apply, hne, Ne.symm hne] at hcoord
  let Y := I.image unit
  let B' := B.compl₂ (Fintype.linearCombination (ZMod 2) f)
  have hY : Y.Nonempty := hI.image unit
  have hYcard : Y.card = I.card := Finset.card_image_of_injective I hunit
  have heval (a : E) (v : V) : B' a (unit v) = B a (f v) := by
    simp [B', unit, Fintype.linearCombination_apply_single]
  have hsum (a : E) : (∑ z ∈ Y, binarySign (B' a z)) =
      ∑ v ∈ I, binarySign (B a (f v)) := by
    dsimp [Y]
    rw [Finset.sum_image]
    · exact Finset.sum_congr rfl (fun v _ => congrArg binarySign (heval a v))
    · exact fun v _ w _ h => hunit h
  have hbias' : η * A.card * Y.card ≤ |∑ a ∈ A, ∑ z ∈ Y, binarySign (B' a z)| := by
    simpa only [hYcard, hsum] using hbias
  obtain ⟨A', Z, hAA, hZY, hA', hZ, hrow, hcol, c, hc⟩ :=
    approximate_duality_global_bias B' A Y hA hY n hambient η hη₀ hη₁ hbias' K hK t hpower
  let I' := I.filter (fun v => unit v ∈ Z)
  have hI'image : I'.image unit = Z := by
    apply Finset.Subset.antisymm
    · intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hv).2
    · intro z hz
      obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (hZY hz)
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, heq.symm ▸ hz⟩, heq⟩
  have hI'card : I'.card = Z.card := by
    rw [← hI'image, Finset.card_image_of_injective I' hunit]
  have hI' : I'.Nonempty := Finset.card_pos.mp (by rw [hI'card]; exact hZ.card_pos)
  refine ⟨A', I', hAA, Finset.filter_subset _ _, hA', hI', hrow, ?_, c, ?_⟩
  · simpa only [hYcard, hI'card] using hcol
  · intro x hx v hv
    rw [← heval]
    exact hc x hx (unit v) (Finset.mem_filter.mp hv).2

end BinaryAdjacencyRank
