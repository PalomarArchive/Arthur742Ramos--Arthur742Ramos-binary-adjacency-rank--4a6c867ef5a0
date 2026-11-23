module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- An even number of labels in one binary affine coset has its sum in
the parallel linear space. -/
theorem binary_even_affine_sum_mem {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module (ZMod 2) E]
    (U : Submodule (ZMod 2) E) (a : E) (x : I → E)
    (hcard : Even (Fintype.card I)) (hx : ∀ i, x i-a ∈ U) : (∑ i, x i) ∈ U := by
  have hsum : (∑ i, (x i-a)) ∈ U := U.sum_mem (fun i _ => hx i)
  have hc : (Fintype.card I : ZMod 2) = 0 := ZMod.natCast_eq_zero_iff_even.mpr hcard
  have hsmul : (Fintype.card I) • a = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod 2),hc,zero_smul]
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,hsmul,sub_zero] using hsum

/-- Main positions and a baseline reserve have a linear-space sum as
soon as their combined selected cardinality has the calibration parity. -/
theorem binary_even_main_reserve_sum_mem {P Q E : Type*} [Fintype P]
    [AddCommGroup E] [Module (ZMod 2) E]
    (U : Submodule (ZMod 2) E) (a : E) (x : P → E) (f : Q → E) (R : Finset Q)
    (hcard : Even (Fintype.card P+R.card))
    (hx : ∀ p, x p-a ∈ U) (hf : ∀ q ∈ R, f q-a ∈ U) :
    ((∑ p, x p)+∑ q ∈ R, f q) ∈ U := by
  classical
  have hh := binary_even_affine_sum_mem U a (Sum.elim x (fun q : R => f q.val))
    (by simpa only [Fintype.card_sum,Fintype.card_coe] using hcard)
    (by rintro (p|q); exact hx p; exact hf q.val q.property)
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_coe_sort] using hh
end BinaryAdjacencyRank
