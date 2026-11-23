module
public import BinaryAdjacencyRank.BlockChoiceAnchors
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal transfer/panel/fixed candidate types form alternative
blocks. Every selector is injective, its range is exactly its chosen
alternatives, and every block has a baseline anchor. -/
theorem exists_full_reserve_choice_blocks {K J : Type*} [Fintype K] [DecidableEq K]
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
    ∃ (block : Q → B) (alt : Q → Bool) (bits : S → B → Bool),
      (∀ s, Function.Injective (f s)) ∧
      (∀ s z, z ∈ Finset.univ.image (f s) ↔ alt z = bits s (block z)) ∧
      (∀ s b, ∃ z ∈ Finset.univ.image (f s), block z = b) ∧
      ∀ s c, alt (f s c) = bits s (block (f s c)) := by
  classical
  dsimp only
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
  let block : Q → B := fun z => match z with
    | .inl (.inl ⟨u,(b,a)⟩) => .inl (.inl (u,b))
    | .inl (.inr ⟨u,(a,v)⟩) => .inl (.inr u)
    | .inr c => .inr c
  let alt : Q → Bool := fun z => match z with
    | .inl (.inl ⟨u,(b,a)⟩) => a
    | .inl (.inr ⟨u,(a,v)⟩) => a
    | .inr c => false
  let bits : S → B → Bool := fun s z => match z with
    | .inl (.inl (u,b)) => s.1 u b
    | .inl (.inr u) => s.2 u.1 u.2
    | .inr c => false
  let proj : Q → P := fun z => match z with
    | .inl (.inl ⟨u,(b,a)⟩) => .inl (.inl (u,b))
    | .inl (.inr ⟨u,(a,v)⟩) => .inl (.inr ⟨u,v⟩)
    | .inr c => .inr c
  have hleft (s : S) : Function.LeftInverse proj (f s) := by
    rintro ((⟨u,b⟩|⟨u,v⟩)|c) <;> rfl
  have hbits (s : S) (c : P) : alt (f s c) = bits s (block (f s c)) := by
    rcases c with ((⟨u,b⟩|⟨u,v⟩)|c) <;> rfl
  have hright (s : S) (z : Q) (hz : alt z = bits s (block z)) : f s (proj z) = z := by
    rcases z with ((⟨u,b,a⟩|⟨u,a,v⟩)|c)
    · change a = s.1 u b at hz
      change Sum.inl (Sum.inl (⟨u,(b,s.1 u b)⟩ : AT)) = Sum.inl (Sum.inl ⟨u,(b,a)⟩)
      rw [hz]
    · change a = s.2 u.1 u.2 at hz
      change Sum.inl (Sum.inr (⟨u,(s.2 u.1 u.2,v)⟩ : AP)) = Sum.inl (Sum.inr ⟨u,(a,v)⟩)
      rw [hz]
    · rfl
  refine ⟨block,alt,bits,(fun s => (hleft s).injective),?_,?_,hbits⟩
  · intro s z
    constructor
    · intro hz
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hz
      exact hbits s c
    · intro hz
      exact Finset.mem_image.mpr ⟨proj z,Finset.mem_univ _,hright s z hz⟩
  · intro s b
    rcases b with ((⟨u,b⟩|u)|c)
    · exact ⟨f s (Sum.inl (Sum.inl (u,b))),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩
    · let v := Classical.choice (hside u.1)
      exact ⟨f s (Sum.inl (Sum.inr ⟨u,v⟩)),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩
    · exact ⟨f s (Sum.inr c),Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,rfl⟩
end BinaryAdjacencyRank
