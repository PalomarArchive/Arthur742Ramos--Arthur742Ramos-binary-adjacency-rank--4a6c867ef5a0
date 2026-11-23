module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- In a directed group-degree sum, each edge indicator has at most two
copies with the same underlying unordered endpoints, including itself. -/
theorem directed_group_edge_duplicate_count {I : Type*} [Fintype I] [DecidableEq I]
    (S : Finset I) (e : S × I) :
    (Finset.univ.filter (fun f : S × I =>
      (f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val))).card ≤ 2 := by
  classical
  let enc : (S × I) → I × I := fun f => (f.1.val,f.2)
  have hinj : Function.Injective enc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    change (a.val,b) = (c.val,d) at h
    apply Prod.ext
    · exact Subtype.ext (congrArg (fun x : I × I => x.1) h)
    · exact congrArg (fun x : I × I => x.2) h
  let T := Finset.univ.filter (fun f : S × I =>
    (f.1.val = e.1.val ∧ f.2 = e.2) ∨ (f.1.val = e.2 ∧ f.2 = e.1.val))
  have hsub : T.image enc ⊆ {enc e,(enc e).swap} := by
    intro xy hxy
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hxy
    have hh := (Finset.mem_filter.mp hf).2
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rcases hh with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
  calc
    _ = (T.image enc).card := (Finset.card_image_of_injective T hinj).symm
    _ ≤ ({enc e,(enc e).swap} : Finset (I × I)).card := Finset.card_le_card hsub
    _ ≤ 2 := by simpa only [Finset.card_singleton] using Finset.card_insert_le (enc e) ({(enc e).swap} : Finset (I × I))
end BinaryAdjacencyRank
