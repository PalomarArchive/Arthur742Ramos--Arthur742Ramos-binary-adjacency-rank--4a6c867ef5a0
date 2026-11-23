module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- One baseline anchor per alternative block excludes every free edge
from every allowed choice of whole alternatives. This covers transfer pairs
and panel blocks with the same finite argument. -/
theorem exists_block_choice_anchors {Q B : Type*} [DecidableEq Q]
    (R : Finset Q) (block : Q → B) (alt : Q → Bool) (baseline : B → Bool)
    (hR : ∀ q, q ∈ R ↔ alt q = baseline (block q))
    (hblock : ∀ b, ∃ q ∈ R, block q = b) :
    ∃ anchor : Q → Q, (∀ q, anchor q ∈ R) ∧ (∀ q, block (anchor q) = block q) ∧
      ∀ T : Finset Q, (∃ bits : B → Bool, ∀ q ∈ T, alt q = bits (block q)) →
        ∀ q, q ∉ R → ¬(q ∈ T ∧ anchor q ∈ T) := by
  classical
  choose a ha hba using hblock
  let anchor : Q → Q := fun q => a (block q)
  have hanchor (q : Q) : anchor q ∈ R := ha (block q)
  have hblocks (q : Q) : block (anchor q) = block q := hba (block q)
  refine ⟨anchor,hanchor,hblocks,?_⟩
  intro T hT q hq hboth
  obtain ⟨bits,hbits⟩ := hT
  have h₁ := hbits q hboth.1
  have h₂ := hbits (anchor q) hboth.2
  have h₃ := (hR (anchor q)).mp (hanchor q)
  rw [hblocks] at h₂ h₃
  apply hq ((hR q).mpr ?_)
  exact h₁.trans (h₂.symm.trans h₃)
end BinaryAdjacencyRank
