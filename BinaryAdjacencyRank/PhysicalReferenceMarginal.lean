module
public import BinaryAdjacencyRank.MomentConditionalMarginal
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Moment completion gives the actual exposed marginal of the physical
zero-sum reference law. The exposed block may contain an entire packet;
its physical label shift and the original reserve sum are retained. -/
theorem physical_reference_conditioned_marginal {Ω I J W E : Type*}
    [Fintype Ω] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (hmass : ∑ ω, μ ω=1)
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (exposed : Ω → E) (exposedBase : E) (shift : Ω → W)
    (hshift : ∀ ω, j (shift ω)=exposed ω-exposedBase)
    (w : W) (hw : j w=(∑ i, base i)+exposedBase+reserve)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    let Z := ∑ p : Ω × (∀ i, X i), if (∑ i, raw i (p.2 i))+exposed p.1+reserve=0
      then μ p.1*(1/(Fintype.card (∀ i, X i):ℝ)) else 0
    let marginal := fun ω : Ω =>
      (∑ x : (∀ i, X i), if (∑ i, raw i (x i))+exposed ω+reserve=0
        then μ ω*(1/(Fintype.card (∀ i, X i):ℝ)) else 0)/Z
    0 < Z ∧ (∀ ω, 0 ≤ marginal ω) ∧ (∑ ω, marginal ω)=1 ∧
      ∀ ω, (1-4*ε)*μ ω ≤ marginal ω ∧ marginal ω ≤ (1+4*ε)*μ ω := by
  classical
  have hsum (x : ∀ i, X i) : j (∑ i, row i (x i)) = (∑ i, raw i (x i))-(∑ i, base i) := by
    rw [map_sum]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib]
  have hiff (ω : Ω) (x : ∀ i, X i) :
      (∑ i, row i (x i)) = -w-shift ω ↔ (∑ i, raw i (x i))+exposed ω+reserve=0 := by
    constructor
    · intro h
      have hh := congrArg j h
      rw [hsum,map_sub,map_neg,hw,hshift] at hh
      have hmain : (∑ i, raw i (x i)) = -exposed ω-reserve := by
        calc
          _ = ((∑ i, raw i (x i))-(∑ i, base i))+(∑ i, base i) := by abel
          _ = (-((∑ i, base i)+exposedBase+reserve)-(exposed ω-exposedBase))+(∑ i, base i) := by rw [hh]
          _ = _ := by abel
      rw [hmain]
      abel
    · intro h
      apply hj
      rw [hsum,map_sub,map_neg,hw,hshift]
      have hmain : (∑ i, raw i (x i)) = -exposed ω-reserve := by
        have hh : (∑ i, raw i (x i))+exposed ω = -reserve := eq_neg_of_add_eq_zero_left h
        calc
          _ = ((∑ i, raw i (x i))+exposed ω)-exposed ω := by abel
          _ = -reserve-exposed ω := by rw [hh]
          _ = _ := by abel
      rw [hmain]
      abel
  have hh := moment_completion_conditioned_marginal μ hμ hmass row E₀ g hmoment hgap ε hε hεhalf hmix
    (fun ω => -w-shift ω)
  simpa only [hiff] using hh
end BinaryAdjacencyRank
