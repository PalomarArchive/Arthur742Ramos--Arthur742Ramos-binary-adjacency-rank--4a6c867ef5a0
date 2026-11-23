module
public import BinaryAdjacencyRank.CountingFourier
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact Fourier inversion for the sum of independent finite weighted
samples; repeated labels retain their physical probability weights. -/
theorem weighted_sum_fourier_inversion {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)] (μ : I → Ω → ℝ) (f : I → Ω → E) (v : E) :
    (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ ω : I → Ω, if (∑ i, f i (ω i)) = v then ∏ i, μ i (ω i) else 0) =
      ∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, (∑ x : Ω, μ i x * binarySign (L (f i x))) := by
  classical
  have ht (L : Module.Dual (ZMod 2) E) (ω : I → Ω) :
      (∏ i, μ i (ω i)) * binarySign (L ((∑ i, f i (ω i))-v)) =
      binarySign (L v) * ∏ i, (μ i (ω i) * binarySign (L (f i (ω i)))) := by
    simp only [ZModModule.sub_eq_add,map_add,map_sum,binarySign_add,binarySign_sum,Finset.prod_mul_distrib]
    ring
  calc
    _ = ∑ ω : I → Ω, (∏ i, μ i (ω i)) *
        (if (∑ i, f i (ω i)) = v then (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> ring
    _ = ∑ ω : I → Ω, (∏ i, μ i (ω i)) *
        ∑ L : Module.Dual (ZMod 2) E, binarySign (L ((∑ i, f i (ω i))-v)) := by
      simp only [sum_binarySign_dual,sub_eq_zero]
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro L _
      rw [Fintype.prod_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun ω _ => ht L ω)

/-- Weighted independent sums mix from the intrinsic Fourier gap of their
actual finite marginal laws. -/
theorem weighted_sum_mixing_of_gap {I Ω E : Type*} [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) (f : I → Ω → E)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) → |∑ x, μ i x * binarySign (L (f i x))| ≤ ρ)
    (v : E) :
    |(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      (∑ ω : I → Ω, if (∑ i, f i (ω i)) = v then ∏ i, μ i (ω i) else 0) - 1| ≤
      ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ) * ρ^Fintype.card I := by
  classical
  let c := fun i (L : Module.Dual (ZMod 2) E) => ∑ x, μ i x * binarySign (L (f i x))
  let F := fun L : Module.Dual (ZMod 2) E => binarySign (L v) * ∏ i, c i L
  have hc₀ (i : I) : c i 0 = 1 := by simp [c,binarySign,hmass]
  have hF₀ : F 0 = 1 := by simp only [F,LinearMap.zero_apply,
    show binarySign (0 : ZMod 2) = 1 from rfl,hc₀,Finset.prod_const_one,mul_one]
  have he := Finset.sum_erase_add (Finset.univ : Finset (Module.Dual (ZMod 2) E)) F (Finset.mem_univ 0)
  have hsum : (∑ L : Module.Dual (ZMod 2) E, F L)-1 =
      ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, F L := by
    rw [hF₀] at he
    linarith only [he]
  rw [weighted_sum_fourier_inversion]
  change |(∑ L : Module.Dual (ZMod 2) E, F L)-1| ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, |F L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, ρ^Fintype.card I := by
      apply Finset.sum_le_sum
      intro L hL
      have hL₀ := (Finset.mem_erase.mp hL).1
      simp only [F,abs_mul,binarySign_abs,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _i : I, ρ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hgap i L hL₀)
        _ = _ := by simp
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ 0),Finset.card_univ]

/-- Weighted completion probabilities have their explicit full-space
uniform center and two-sided relative error. -/
theorem weighted_sum_completion_probability_bounds {I Ω E : Type*}
    [Fintype I] [DecidableEq I] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (μ : I → Ω → ℝ) (hmass : ∀ i, (∑ x, μ i x) = 1) (f : I → Ω → E)
    (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) → |∑ x, μ i x * binarySign (L (f i x))| ≤ ρ)
    (ε : ℝ) (hmix : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*ρ^Fintype.card I ≤ ε)
    (v : E) :
    (1-ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) ≤
      (∑ ω : I → Ω, if (∑ i, f i (ω i)) = v then ∏ i, μ i (ω i) else 0) ∧
    (∑ ω : I → Ω, if (∑ i, f i (ω i)) = v then ∏ i, μ i (ω i) else 0) ≤
      (1+ε)/(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) := by
  have hh := (weighted_sum_mixing_of_gap μ hmass f ρ hρ hgap v).trans hmix
  have hlo := (abs_le.mp hh).1
  have hhi := (abs_le.mp hh).2
  have hc : (0 : ℝ) < Fintype.card (Module.Dual (ZMod 2) E) := by exact_mod_cast Fintype.card_pos
  constructor
  · apply (div_le_iff₀ hc).mpr
    nlinarith only [hlo]
  · apply (le_div_iff₀ hc).mpr
    nlinarith only [hhi]
end BinaryAdjacencyRank
