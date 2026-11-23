module
public import BinaryAdjacencyRank.RowCharacterQuotient
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A feasible matrix translates the actual affine row constraints and
fixed column sums onto the sum-zero row space of the row coannihilator. -/
theorem exists_affine_row_domain_equiv {I V : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module (ZMod 2) V]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (x₀ : I → V) (W : V) (hx₀ : (∑ i, x₀ i) = W) :
    Nonempty ({x : I → V // (∑ i, x i) = W ∧ ∀ i φ, φ ∈ D → φ (x i) = φ (x₀ i)} ≃
      sumZeroRowSpace (I := I) (E := D.dualCoannihilator)) := by
  classical
  let U := {x : I → V // (∑ i, x i) = W ∧ ∀ i φ, φ ∈ D → φ (x i) = φ (x₀ i)}
  let E := D.dualCoannihilator
  have hrow (x : U) (i : I) : x.val i - x₀ i ∈ E := by
    rw [Submodule.mem_dualCoannihilator]
    intro φ hφ
    rw [map_sub, x.property.2 i φ hφ, sub_self]
  let toFun : U → sumZeroRowSpace (I := I) (E := E) := fun x =>
    ⟨(fun i => ⟨x.val i - x₀ i, hrow x i⟩), by
      apply (mem_sumZeroRowSpace _).mpr
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_zero]
      rw [Finset.sum_sub_distrib, x.property.1, hx₀, sub_self]⟩
  have hsum (u : sumZeroRowSpace (I := I) (E := E)) :
      (∑ i, (u.val i).val) = (0 : V) := by
    have hh := (mem_sumZeroRowSpace _).mp u.property
    have hv := congrArg (fun v : E => (v : V)) hh
    simpa only [Submodule.coe_sum, Submodule.coe_zero] using hv
  let invFun : sumZeroRowSpace (I := I) (E := E) → U := fun u =>
    ⟨(fun i => x₀ i + (u.val i).val), by
      constructor
      · rw [Finset.sum_add_distrib, hx₀, hsum u, add_zero]
      · intro i φ hφ
        rw [map_add, (Submodule.mem_dualCoannihilator _).mp (u.val i).property φ hφ, add_zero]⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    apply Subtype.ext
    funext i
    change x₀ i + (x.val i - x₀ i) = x.val i
    abel
  · intro u
    apply Subtype.ext
    funext i
    apply Subtype.ext
    change x₀ i + (u.val i).val - x₀ i = (u.val i).val
    abel
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Exact number of matrices with the registered row equations and
prescribed column sums, using the genuine affine constraint fibre. -/
theorem affine_row_domain_card {I V : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (x₀ : I → V) (W : V) (hx₀ : (∑ i, x₀ i) = W) :
    Nat.card {x : I → V // (∑ i, x i) = W ∧ ∀ i φ, φ ∈ D → φ (x i) = φ (x₀ i)} =
      2 ^ ((Fintype.card I - 1) * (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D)) := by
  classical
  letI : Finite V := Module.finite_of_finite (ZMod 2)
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype (sumZeroRowSpace (I := I) (E := D.dualCoannihilator)) := Fintype.ofFinite _
  obtain ⟨e⟩ := exists_affine_row_domain_equiv D x₀ W hx₀
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2),
    ZMod.card, sumZeroRowSpace_finrank]
  have hdim : Module.finrank (ZMod 2) D.dualCoannihilator =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D := by
    have hh := Subspace.finrank_add_finrank_dualCoannihilator_eq D
    omega
  rw [hdim]
end BinaryAdjacencyRank
