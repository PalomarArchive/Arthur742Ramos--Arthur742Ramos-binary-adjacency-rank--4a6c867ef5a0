module
public import BinaryAdjacencyRank.FullReserveChoiceBlocks
public import BinaryAdjacencyRank.SelectionFamilyParityCompletion
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal full reserve selection family admits one row-compatible
completion preserving every selected graph and all its degrees. -/
theorem full_reserve_selection_parity_completion {Main K J : Type*} [Fintype Main] [DecidableEq Main] [Fintype K] [DecidableEq K]
    [Fintype J] [DecidableEq J] (cap : K → ℕ) (p q : J → ℕ) (p₀ : ℕ)
    (hside : ∀ j, Nonempty (Fin (p j) ⊕ Fin (q j))) :
    let T := Σ k, Fin (cap k)
    let AT := Σ _u : T, Bool × Bool
    let CT := T × Bool
    let AP := Σ u : J × Bool, Bool × (Fin (p u.1) ⊕ Fin (q u.1))
    let CP := Σ u : J × Bool, Fin (p u.1) ⊕ Fin (q u.1)
    let Q := (AT ⊕ AP) ⊕ Fin p₀
    let P := (CT ⊕ CP) ⊕ Fin p₀
    let B := (CT ⊕ (J × Bool)) ⊕ Fin p₀
    let S := (T → Bool → Bool) × (J → Bool → Bool)
    let f : S → P → Q := fun s => Sum.map
      (Sum.map (fun x : CT => (⟨x.1,(x.2,s.1 x.1 x.2)⟩ : AT))
        (fun x : CP => (⟨x.1,(s.2 x.1.1 x.1.2,x.2)⟩ : AP))) id
    ∀ (G : SimpleGraph (Main ⊕ Q)) (baseline : S),
      (∀ c, Even ((G.comap (Sum.map id (f baseline))).degree (Sum.inr c))) →
      ∃ H : SimpleGraph (Main ⊕ Q),
        (∀ q, (∑ v ∈ ((Finset.univ.image (Sum.inl : Main → Main ⊕ Q)) ∪
          (Finset.univ.image (f baseline)).image Sum.inr),
            H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
        (∀ x y, H.Adj (Sum.inl x) (Sum.inl y) ↔ G.Adj (Sum.inl x) (Sum.inl y)) ∧
        (∀ s, H.comap (Sum.map id (f s)) = G.comap (Sum.map id (f s))) ∧
        ∀ s v, (H.comap (Sum.map id (f s))).degree v = (G.comap (Sum.map id (f s))).degree v := by
  classical
  dsimp only
  obtain ⟨block,alt,bits,hf,hR,hblock,hbits⟩ := exists_full_reserve_choice_blocks cap p q p₀ hside
  intro G baseline heven
  exact exists_selection_family_reserve_completion G _ hf baseline block alt (bits baseline)
    (hR baseline) (hblock baseline) (fun s => ⟨bits s,hbits s⟩) heven
end BinaryAdjacencyRank
