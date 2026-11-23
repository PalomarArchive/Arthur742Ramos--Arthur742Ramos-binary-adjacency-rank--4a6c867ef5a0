module
public import BinaryAdjacencyRank.Foundations
public import Mathlib.Logic.Equiv.Set
public import Mathlib.Logic.Equiv.Sum
public section
open scoped Classical
namespace BinaryAdjacencyRank

/-- A disjoint row and packet block extends to a complete physical role frame. -/
theorem exists_finite_block_frame {I K P : Type} (e : (I ⊕ K) ↪ P) :
    ∃ frame : (I ⊕ (K ⊕ {p : P // p ∉ Set.range e})) ≃ P,
      (∀ i, frame (.inl i)=e (.inl i)) ∧
      (∀ k, frame (.inr (.inl k))=e (.inr k)) ∧
      ∀ p : {p : P // p ∉ Set.range e}, frame (.inr (.inr p))=p.val := by
  classical
  let E := {p : P // p ∉ Set.range e}
  let f := (Equiv.sumAssoc I K E).symm.trans
    ((Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl E)).trans
      (Equiv.Set.sumCompl (Set.range e)))
  exact ⟨f,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

/-- A center outside a finite neighbor set gives an injective star exposure. -/
theorem exists_finite_star_embedding {P : Type} [DecidableEq P] (p : P) (S : Finset P)
    (hp : p ∉ S) : ∃ e : (Unit ⊕ S) ↪ P,
      e (.inl ())=p ∧ ∀ s : S, e (.inr s)=s.val := by
  classical
  refine ⟨⟨Sum.elim (fun _ => p) Subtype.val,?_⟩,rfl,fun _ => rfl⟩
  intro a b h
  cases a with
  | inl u =>
    cases b with
    | inl v => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr s =>
      change p=s.val at h
      exact False.elim (hp (h ▸ s.property))
  | inr s =>
    cases b with
    | inl u =>
      change s.val=p at h
      exact False.elim (hp (h.symm ▸ s.property))
    | inr t => exact congrArg Sum.inr (Subtype.ext h)
end BinaryAdjacencyRank
