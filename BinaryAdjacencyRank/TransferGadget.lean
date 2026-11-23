module
public import BinaryAdjacencyRank.TransferDirectionPartition
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Four actual reserve alternatives implement one ternary transfer unit.
Each choice uses two vertices; ordinary loads are unchanged, every reserve
alternative has its prescribed degree, and compatible alternatives are independent. -/
theorem exists_two_pair_transfer_graph {I O : Type*}
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (heven : Even (Fintype.card I)) (v : I → ℤ)
    (hv : ∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) (hzero : ∑ i, v i = 0)
    (R : Bool → Finset O) :
    ∃ G : SimpleGraph ((I ⊕ O) ⊕ (Bool × Bool)),
      (∀ b a, G.degree (Sum.inr (b, a)) = Fintype.card I / 2 + (R b).card) ∧
      (∀ x y : Bool × Bool, ¬G.Adj (Sum.inr x) (Sum.inr y)) ∧
      (∀ s : Bool → Bool, ∀ o : O,
        (∑ b : Bool, if G.Adj (Sum.inl (Sum.inr o)) (Sum.inr (b, s b)) then (1 : ℤ) else 0) =
        ∑ b : Bool, if o ∈ R b then (1 : ℤ) else 0) ∧
      (∀ i : I,
        (∑ b : Bool, if G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (b, b)) then (1 : ℤ) else 0) = 1) ∧
      ∀ q : ℤ, (q = -1 ∨ q = 0 ∨ q = 1) → ∃ s : Bool → Bool,
        ∀ i : I,
          (∑ b : Bool, if G.Adj (Sum.inl (Sum.inl i)) (Sum.inr (b, s b)) then (1 : ℤ) else 0) - 1 =
          q * v i := by
  classical
  obtain ⟨A, B, hcard, hdiff, hbase⟩ := exists_transfer_direction_partition heven v hv hzero
  let C : Bool → Bool → Finset I := fun b a => if a then A b else B b
  let G : SimpleGraph ((I ⊕ O) ⊕ (Bool × Bool)) := {
    Adj := fun x y => match x, y with
      | Sum.inl (Sum.inl i), Sum.inr (b, a) => i ∈ C b a
      | Sum.inr (b, a), Sum.inl (Sum.inl i) => i ∈ C b a
      | Sum.inl (Sum.inr o), Sum.inr (b, _) => o ∈ R b
      | Sum.inr (b, _), Sum.inl (Sum.inr o) => o ∈ R b
      | _, _ => False
    symm := ⟨by
      intro x y
      rcases x with (i | o) | ⟨b, a⟩ <;> rcases y with (j | p) | ⟨d, c⟩ <;> exact id⟩
    loopless := ⟨by
      intro x
      rcases x with (i | o) | ⟨b, a⟩ <;> simp⟩ }
  letI : DecidableRel G.Adj := fun _ _ => Classical.propDecidable _
  have hdeg (b a : Bool) : G.degree (Sum.inr (b, a)) = Fintype.card I / 2 + (R b).card := by
    have hh := G.degree_eq_sum_if_adj (R := ℕ) (Sum.inr (b, a))
    simp only [Nat.cast_id] at hh
    rw [hh]
    simp only [Fintype.sum_sum_type]
    have hR : (∑ o : O, if G.Adj (Sum.inr (b, a)) (Sum.inl (Sum.inr o)) then (1 : ℕ) else 0) = (R b).card := by
      calc
        _ = ∑ o : O, if o ∈ R b then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro o _
          simp only [G]
          split_ifs <;> rfl
        _ = (R b).card := by simp
    rw [hR]
    simp only [G, ite_false]
    simp only [Finset.sum_const_zero, add_zero, ← Finset.sum_filter]
    cases a
    · simpa [C] using congrArg (fun n => n + (R b).card) (hcard b).2
    · simpa [C] using congrArg (fun n => n + (R b).card) (hcard b).1
  refine ⟨G, hdeg, (by intro x y; exact not_false), ?_, ?_, ?_⟩
  · intro s o
    apply Finset.sum_congr rfl
    intro b _
    simp only [G]
    split_ifs <;> rfl
  · intro i
    simpa [G, C, Fintype.sum_bool, add_comm] using hbase i
  · intro q hq
    rcases hq with hq | hq | hq
    · refine ⟨fun _ => false, ?_⟩
      intro i
      have hd := hdiff true i
      have hb := hbase i
      simp only [G, C, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at *
      rw [hq]
      linarith
    · refine ⟨fun b => b, ?_⟩
      intro i
      have hb := hbase i
      simpa [G, C, Fintype.sum_bool, hq, add_comm] using sub_eq_zero.mpr hb
    · refine ⟨fun _ => true, ?_⟩
      intro i
      have hd := hdiff false i
      have hb := hbase i
      simp only [G, C, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte] at *
      rw [hq]
      linarith
end BinaryAdjacencyRank
