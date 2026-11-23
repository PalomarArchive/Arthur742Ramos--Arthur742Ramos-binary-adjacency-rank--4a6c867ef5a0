module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Choosing vertices from disjoint positional banks preserves physical
identity even when their binary labels coincide. -/
theorem disjoint_banks_filling_injective {I V : Type*}
    (banks : I → Finset V) (hbank : Pairwise (fun i j => Disjoint (banks i) (banks j)))
    (f : I → V) (hf : ∀ i, f i ∈ banks i) : Function.Injective f := by
  intro i j hij
  by_contra hne
  have hd := Finset.disjoint_left.mp (hbank hne)
  exact hd (hf i) (hij.symm ▸ hf j)

/-- An injective selection of candidate roles remains physically
injective after all selected main and reserve vertices are filled. -/
theorem physical_main_reserve_filling_injective {P Q C V : Type*}
    (banks : P ⊕ Q → Finset V)
    (hbank : Pairwise (fun i j => Disjoint (banks i) (banks j)))
    (x : P → V) (f : Q → V) (hx : ∀ p, x p ∈ banks (Sum.inl p))
    (hf : ∀ q, f q ∈ banks (Sum.inr q)) (s : C → Q) (hs : Function.Injective s) :
    Function.Injective (Sum.elim x (fun c => f (s c))) := by
  have hwhole : Function.Injective (Sum.elim x f) :=
    disjoint_banks_filling_injective banks hbank (Sum.elim x f) (by rintro (p|q); exact hx p; exact hf q)
  have hmap : Function.Injective (Sum.map id s : P ⊕ C → P ⊕ Q) :=
    by
      rintro (p|q) (p'|q') h
      · exact congrArg Sum.inl (Sum.inl.inj h)
      · cases h
      · cases h
      · exact congrArg Sum.inr (hs (Sum.inr.inj h))
  have he : Sum.elim x (fun c => f (s c)) = (Sum.elim x f) ∘ Sum.map id s := by
    funext v
    cases v <;> rfl
  rw [he]
  exact hwhole.comp hmap
end BinaryAdjacencyRank
