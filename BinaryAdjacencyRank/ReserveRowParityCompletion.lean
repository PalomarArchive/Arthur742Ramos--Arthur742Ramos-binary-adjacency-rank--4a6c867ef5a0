module
public import BinaryAdjacencyRank.FreeEdgeParity
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Completing only the unselected reserve rows requires even baseline
reserve degrees. It leaves the selected graph and every allowed reserve
choice intact before the main-to-main graph has been specified. -/
theorem exists_reserve_rows_compatible_completion {P Q : Type*}
    [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    (G : SimpleGraph (P ⊕ Q)) (R : Finset Q) (anchor : Q → Q)
    (hanchor : ∀ q, q ∉ R → anchor q ∈ R)
    (Allowed : Finset (P ⊕ Q) → Prop)
    (hallowed : ∀ T, Allowed T → ∀ q, q ∉ R → ¬(Sum.inr q ∈ T ∧ Sum.inr (anchor q) ∈ T))
    (hselected : ∀ q ∈ R,
      (∑ v ∈ ((Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr),
        G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) :
    let S := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
    ∃ H : SimpleGraph (P ⊕ Q),
      (∀ q, (∑ v ∈ S, H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ G.Adj u v) ∧
      ∀ T, Allowed T → ∀ u ∈ T, ∀ v ∈ T, H.Adj u v ↔ G.Adj u v := by
  classical
  dsimp only
  let S := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
  let U : Set (P ⊕ Q) := {v | ∃ q, q ∉ R ∧ v = Sum.inr q}
  let a : P ⊕ Q → P ⊕ Q := Sum.elim Sum.inl (fun q => Sum.inr (anchor q))
  have hinr (q : Q) : Sum.inr q ∈ S ↔ q ∈ R := by simp [S]
  have hUS : ∀ u ∈ U, u ∉ S := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := hu
    exact fun hh => hq ((hinr q).mp hh)
  have ha : ∀ u ∈ U, a u ∈ S := by
    intro u hu
    obtain ⟨q,hq,rfl⟩ := hu
    exact (hinr (anchor q)).mpr (hanchor q hq)
  have hP : ∀ T, Allowed T → ∀ u ∈ U, ¬(u ∈ T ∧ a u ∈ T) := by
    intro T hT u hu
    obtain ⟨q,hq,rfl⟩ := hu
    exact hallowed T hT q hq
  obtain ⟨H,hU,hbase,hchoice⟩ := exists_choice_preserving_parity_completion G S U hUS a ha Allowed hP
  refine ⟨H,?_,hbase,hchoice⟩
  intro q
  by_cases hq : q ∈ R
  · have hqS := (hinr q).mpr hq
    calc
      _ = ∑ v ∈ S, G.adjMatrix (ZMod 2) (Sum.inr q) v := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [SimpleGraph.adjMatrix_apply,hbase (Sum.inr q) hqS v hv]
      _ = 0 := hselected q hq
  · exact hU (Sum.inr q) ⟨q,hq,rfl⟩
end BinaryAdjacencyRank
