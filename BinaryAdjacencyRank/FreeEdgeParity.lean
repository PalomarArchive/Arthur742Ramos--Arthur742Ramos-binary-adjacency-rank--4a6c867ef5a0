module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- One free edge from each unselected vertex to a baseline anchor can
make every unselected row even, preserving every nonfree adjacency. -/
theorem exists_free_edge_parity_completion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (U : Set V)
    (hUS : ∀ u ∈ U, u ∉ S) (a : V → V) (ha : ∀ u ∈ U, a u ∈ S) :
    ∃ H : SimpleGraph V,
      (∀ u ∈ U, (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = 0) ∧
      ∀ u v, (u ∉ U ∨ v ≠ a u) → (v ∉ U ∨ u ≠ a v) → (H.Adj u v ↔ G.Adj u v) := by
  classical
  let A := G.adjMatrix (ZMod 2)
  let δ : V → ZMod 2 := fun u => ∑ v ∈ S, A u v
  let C : V → V → ZMod 2 := fun u v => A u v +
    (if u ∈ U ∧ v = a u then δ u else 0) +
    (if v ∈ U ∧ u = a v then δ v else 0)
  have hA (u v : V) : A u v = A v u := by
    by_cases h : G.Adj u v
    · simp [A, h, h.symm]
    · have hv : ¬G.Adj v u := fun hv => h hv.symm
      simp [A, h, hv]
  have hC (u v : V) : C u v = C v u := by
    dsimp [C]
    rw [hA u v]
    ring
  have hune (u : V) : u ∈ U → u ≠ a u := by
    intro hu heq
    have hh := ha u hu
    rw [← heq] at hh
    exact hUS u hu hh
  have hdiag (u : V) : C u u = 0 := by
    by_cases hu : u ∈ U
    · simp [C, A, hu, hune u hu]
    · simp [C, A, hu]
  let H : SimpleGraph V := {
    Adj := fun u v => C u v ≠ 0
    symm := ⟨fun u v h => by rwa [hC v u]⟩
    loopless := ⟨fun u h => h (hdiag u)⟩ }
  letI : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have hcases (c : ZMod 2) : c = 0 ∨ c = 1 := by
    have hlt := ZMod.val_lt c
    by_cases h : c = 0
    · exact Or.inl h
    · exact Or.inr ((ZMod.val_eq_one (by norm_num) c).mp
        (by have := (ZMod.val_ne_zero c).mpr h; omega))
  have hHA (u v : V) : H.adjMatrix (ZMod 2) u v = C u v := by
    rcases hcases (C u v) with h | h <;> simp [SimpleGraph.adjMatrix_apply, H, h]
  refine ⟨H, ?_, ?_⟩
  · intro u hu
    calc
      (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = ∑ v ∈ S, C u v :=
        Finset.sum_congr rfl (fun v _ => hHA u v)
      _ = 0 := by
        change (∑ v ∈ S, ((A u v + (if u ∈ U ∧ v = a u then δ u else 0)) +
          (if v ∈ U ∧ u = a v then δ v else 0))) = 0

        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hfront : (∑ v ∈ S, if u ∈ U ∧ v = a u then δ u else 0) = δ u := by
          simp [hu, ha u hu]
        have hback : (∑ v ∈ S, if v ∈ U ∧ u = a v then δ v else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro v hv
          have hn : v ∉ U := fun hvU => hUS v hvU hv
          simp [hn]
        rw [hfront, hback, add_zero]
        change δ u + δ u = 0
        exact (eq_neg_iff_add_eq_zero).mp (ZMod.neg_eq_self_mod_two _).symm
  · intro u v hf hg
    have h₁ : ¬(u ∈ U ∧ v = a u) := by tauto
    have h₂ : ¬(v ∈ U ∧ u = a v) := by tauto
    change C u v ≠ 0 ↔ G.Adj u v
    simp only [C, if_neg h₁, if_neg h₂, add_zero, A, SimpleGraph.adjMatrix_apply]
    split_ifs with h <;> simp [h]
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Free-edge parity completion preserves the induced graph of every
allowed choice whose vertices never include both ends of a free edge. -/
theorem exists_choice_preserving_parity_completion {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (U : Set V)
    (hUS : ∀ u ∈ U, u ∉ S) (a : V → V) (ha : ∀ u ∈ U, a u ∈ S)
    (P : Finset V → Prop)
    (hP : ∀ T, P T → ∀ u ∈ U, ¬(u ∈ T ∧ a u ∈ T)) :
    ∃ H : SimpleGraph V,
      (∀ u ∈ U, (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ G.Adj u v) ∧
      ∀ T, P T → ∀ u ∈ T, ∀ v ∈ T, H.Adj u v ↔ G.Adj u v := by
  classical
  obtain ⟨H, hrow, hpres⟩ := exists_free_edge_parity_completion G S U hUS a ha
  have hbase (u : V) (hu : u ∈ S) : u ∉ U := fun h => hUS u h hu
  refine ⟨H, hrow, ?_, ?_⟩
  · intro u hu v hv
    exact hpres u v (Or.inl (hbase u hu)) (Or.inl (hbase v hv))
  · intro T hT u hu v hv
    apply hpres u v
    · by_cases h : u ∈ U
      · right
        intro heq
        exact hP T hT u h ⟨hu, heq ▸ hv⟩
      · exact Or.inl h
    · by_cases h : v ∈ U
      · right
        intro heq
        exact hP T hT v h ⟨hv, heq ▸ hu⟩
      · exact Or.inl h

/-- Once the baseline selected degrees are even, parity completion gives
zero adjacency sum into that baseline for every planned candidate. -/
theorem exists_all_rows_compatible_completion {V : Type*}
    [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (U : Set V)
    (hUS : ∀ u ∈ U, u ∉ S) (hcover : ∀ u, u ∈ S ∨ u ∈ U)
    (a : V → V) (ha : ∀ u ∈ U, a u ∈ S)
    (hselected : ∀ u ∈ S, (∑ v ∈ S, G.adjMatrix (ZMod 2) u v) = 0)
    (P : Finset V → Prop)
    (hP : ∀ T, P T → ∀ u ∈ U, ¬(u ∈ T ∧ a u ∈ T)) :
    ∃ H : SimpleGraph V,
      (∀ u, (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = 0) ∧
      (∀ u ∈ S, ∀ v ∈ S, H.Adj u v ↔ G.Adj u v) ∧
      ∀ T, P T → ∀ u ∈ T, ∀ v ∈ T, H.Adj u v ↔ G.Adj u v := by
  classical
  obtain ⟨H, hrow, hbase, hchoice⟩ := exists_choice_preserving_parity_completion G S U hUS a ha P hP
  refine ⟨H, ?_, hbase, hchoice⟩
  intro u
  rcases hcover u with hu | hu
  · calc
      (∑ v ∈ S, H.adjMatrix (ZMod 2) u v) = ∑ v ∈ S, G.adjMatrix (ZMod 2) u v := by
        apply Finset.sum_congr rfl
        intro v hv
        simp only [SimpleGraph.adjMatrix_apply, hbase u hu v hv]
      _ = 0 := hselected u hu
  · exact hrow u hu
end BinaryAdjacencyRank
