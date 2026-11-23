module
public import BinaryAdjacencyRank.MomentCompletionBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The compatible physical sum target and the actual translated-cell
moment/gap estimates give a positive reference zero-sum configuration and
both completion-probability bounds on the original physical tuples. -/
theorem physical_reference_completion_of_moments {I J W E : Type*}
    [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (w : W) (hw : j w=(∑ i, base i)+reserve)
    (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (L (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ L : Module.Dual (ZMod 2) W, L ≠ 0 →
      |(∑ x : X (.inr i), binarySign (L (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) (hε : ε < 1) :
    (Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).Nonempty ∧
      (1-ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) ≤
        ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).card:ℝ)/
          Fintype.card (∀ i, X i) ∧
      ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0)).card:ℝ)/
          Fintype.card (∀ i, X i) ≤ (1+ε)/(Fintype.card (Module.Dual (ZMod 2) W):ℝ) := by
  classical
  have hsum (x : ∀ i, X i) : j (∑ i, row i (x i)) = (∑ i, raw i (x i))-(∑ i, base i) := by
    rw [map_sum]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib]
  have hiff (x : ∀ i, X i) : (∑ i, row i (x i)) = -w ↔ (∑ i, raw i (x i))+reserve=0 := by
    constructor
    · intro h
      have hh := congrArg j h
      rw [hsum,map_neg,hw] at hh
      have hmain : (∑ i, raw i (x i)) = -reserve := by
        calc
          _ = ((∑ i, raw i (x i))-(∑ i, base i))+(∑ i, base i) := by abel
          _ = -((∑ i, base i)+reserve)+(∑ i, base i) := by rw [hh]
          _ = _ := by abel
      rw [hmain,neg_add_cancel]
    · intro h
      apply hj
      rw [hsum,map_neg,hw]
      have hmain : (∑ i, raw i (x i)) = -reserve := eq_neg_of_add_eq_zero_left h
      rw [hmain]
      abel
  have hset : Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, row i (x i) = -w) =
      Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, raw i (x i))+reserve=0) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hiff]
  have hpos := uniform_moment_sum_fibre_nonempty row E₀ g ε hmoment hgap hmix hε (-w)
  have hbound := uniform_moment_completion_probability_bounds row E₀ g ε hmoment hgap hmix (-w)
  rw [hset] at hpos hbound
  exact ⟨hpos,hbound⟩
end BinaryAdjacencyRank
