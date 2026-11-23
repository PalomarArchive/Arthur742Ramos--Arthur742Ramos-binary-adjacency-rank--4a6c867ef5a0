module

public import BinaryAdjacencyRank.FiniteSumMixing

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Mixing for independently sampled physical vertices. Each positional
law is uniform on its own finite cell; repeated label values are retained.
A uniform Fourier moment bound for the first block and a gap 1-g for the
remaining block imply the quantitative inversion estimate. -/
theorem physical_sum_mixing_of_moments {I J V E : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] [FiniteDimensional (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    (X : I ⊕ J → Finset V) (hX : ∀ i, (X i).Nonempty) (f : I ⊕ J → V → E)
    (E₀ g : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |binaryFourier (f (.inl i)) (X (.inl i)) L| ^ Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |binaryFourier (f (.inr j)) (X (.inr j)) L| ≤ 1 - g) (v : E) :
    |(Fintype.card E : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, {w : V // w ∈ X i}) =>
        ∑ i, f i (x i).val = v)).card : ℝ) /
        (∏ i, ((X i).card : ℝ)) - 1| ≤ Real.exp (E₀ - g * Fintype.card J) := by
  let A := fun i : I ⊕ J => {w : V // w ∈ X i}
  letI : ∀ i, Nonempty (A i) := fun i => (hX i).to_subtype
  have hcoeff (i : I ⊕ J) (L : Module.Dual (ZMod 2) E) :
      (∑ x : A i, binarySign (L (f i x.val))) / Fintype.card (A i) =
        binaryFourier (f i) (X i) L := by
    dsimp only [A]
    rw [Fintype.card_coe]
    have hs : (∑ x : A i, binarySign (L (f i x.val))) =
        ∑ w ∈ X i, binarySign (L (f i w)) :=
      (Finset.sum_subtype (p := fun w : V => w ∈ X i)
        (F := (inferInstance : Fintype (A i))) (X i) (fun w => Iff.rfl)
        (fun w => binarySign (L (f i w)))).symm
    change (∑ x : X i, binarySign (L (f i x.val))) / ((X i).card : ℝ) = _
    rw [hs]
    rfl
  have hm (i : I) : ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : A (.inl i), binarySign (L (f (.inl i) x.val))) / Fintype.card (A (.inl i))| ^
        Fintype.card I ≤ Real.exp E₀ := by
    simpa only [hcoeff] using hmoment i
  have hg (j : J) (L : Module.Dual (ZMod 2) E) (hL : L ≠ 0) :
      |(∑ x : A (.inr j), binarySign (L (f (.inr j) x.val))) / Fintype.card (A (.inr j))| ≤
        Real.exp (-g) := by
    rw [hcoeff]
    exact (hgap j L hL).trans (by linarith only [Real.add_one_le_exp (-g)])
  have h := uniform_sum_mixing_of_moments (fun i (x : A i) => f i x.val) E₀ g hm hg v
  simpa only [A, binary_dual_card, Fintype.card_pi, Fintype.card_coe, Nat.cast_prod] using h

end BinaryAdjacencyRank
