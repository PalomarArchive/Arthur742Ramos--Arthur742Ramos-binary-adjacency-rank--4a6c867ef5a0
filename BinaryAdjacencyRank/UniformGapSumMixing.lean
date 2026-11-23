module
public import BinaryAdjacencyRank.CountingFourier
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent physical samples with a uniform intrinsic Fourier gap mix
on their entire binary label space, with an exact finite dimension cost. -/
theorem uniform_sum_mixing_of_gap {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ) (v : E) :
    |(Fintype.card (Module.Dual (ZMod 2) E) : ℝ) *
      ((Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).card : ℝ) /
        Fintype.card (∀ i, X i) - 1| ≤
      ((Fintype.card (Module.Dual (ZMod 2) E) - 1 : ℕ) : ℝ) * ρ ^ Fintype.card I := by
  classical
  let c := fun i (L : Module.Dual (ZMod 2) E) =>
    (∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)
  let F := fun L : Module.Dual (ZMod 2) E => binarySign (L v) * ∏ i, c i L
  have hc₀ (i : I) : c i 0 = 1 := by
    have hh : (Fintype.card (X i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [c,binarySign,hh]
  have hF₀ : F 0 = 1 := by simp only [F,LinearMap.zero_apply,
    show binarySign (0 : ZMod 2) = 1 from rfl,hc₀,Finset.prod_const_one,mul_one]
  have he := Finset.sum_erase_add (Finset.univ : Finset (Module.Dual (ZMod 2) E)) F (Finset.mem_univ 0)
  have hsum : (∑ L : Module.Dual (ZMod 2) E, F L) - 1 =
      ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, F L := by
    rw [hF₀] at he
    linarith only [he]
  rw [uniform_sum_fourier_inversion]
  change |(∑ L : Module.Dual (ZMod 2) E, F L) - 1| ≤ _
  rw [hsum]
  calc
    _ ≤ ∑ L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, |F L| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _L ∈ (Finset.univ : Finset (Module.Dual (ZMod 2) E)).erase 0, ρ ^ Fintype.card I := by
      apply Finset.sum_le_sum
      intro L hL
      have hL₀ := (Finset.mem_erase.mp hL).1
      simp only [F,abs_mul,binarySign_abs,one_mul,Finset.abs_prod]
      calc
        _ ≤ ∏ _i : I, ρ := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hgap i L hL₀)
        _ = _ := by simp
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ 0),Finset.card_univ]

/-- Below unit relative mixing error, every target label sum has a physical
completion. -/
theorem uniform_sum_fibre_nonempty_of_gap {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hgap : ∀ i L, L ≠ (0 : Module.Dual (ZMod 2) E) →
      |(∑ x : X i, binarySign (L (f i x))) / (Fintype.card (X i) : ℝ)| ≤ ρ)
    (hsmall : ((Fintype.card (Module.Dual (ZMod 2) E) - 1 : ℕ) : ℝ) * ρ ^ Fintype.card I < 1)
    (v : E) : (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, f i (x i) = v)).Nonempty := by
  have hh := uniform_sum_mixing_of_gap f ρ hρ hgap v
  by_contra h
  have hz := Finset.not_nonempty_iff_eq_empty.mp h
  rw [hz,Finset.card_empty,Nat.cast_zero,mul_zero,zero_div,zero_sub,abs_neg,abs_one] at hh
  exact not_le_of_gt hsmall hh
end BinaryAdjacencyRank
