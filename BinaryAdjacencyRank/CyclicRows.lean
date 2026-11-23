module
public import BinaryAdjacencyRank.CyclicAllocation
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Consecutive cyclic incidences of one vertex form an ordinary neighbor set. -/
theorem exists_cyclic_interval_set (t ℓ offset : ℕ) (ht : 0 < t) (hℓ : ℓ ≤ t) :
    ∃ S : Finset (Fin t), S.card = ℓ ∧ ∀ c : Fin t,
      (if c ∈ S then (1 : ℕ) else 0) =
        ∑ k : Fin ℓ, if (offset + (k : ℕ)) % t = (c : ℕ) then 1 else 0 := by
  classical
  let f : Fin ℓ → Fin t := fun k => ⟨(offset + (k : ℕ)) % t, Nat.mod_lt _ ht⟩
  have hf : Function.Injective f := by
    intro i j h
    exact cyclic_interval_injective t ℓ offset ht hℓ (congrArg Fin.val h)
  let S := Finset.univ.image f
  refine ⟨S, ?_, ?_⟩
  · simp [S, Finset.card_image_of_injective _ hf]
  · intro c
    have heq : (∑ x ∈ S, if x = c then (1 : ℕ) else 0) =
        ∑ k : Fin ℓ, if (offset + (k : ℕ)) % t = (c : ℕ) then 1 else 0 := by
      rw [Finset.sum_image (by intro i _ j _ h; exact hf h)]
      apply Finset.sum_congr rfl
      intro k _
      have hh : f k = c ↔ (offset + (k : ℕ)) % t = (c : ℕ) := Fin.ext_iff
      simp only [hh]
    simpa using heq

/-- Allocating row neighborhoods successively from one cyclic list gives
an exact incidence-count identity with the complete prefix of that list. -/
theorem exists_cyclic_row_sets (t m offset : ℕ) (ht : 0 < t)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t) :
    ∃ R : Fin m → Finset (Fin t), (∀ i, (R i).card = d i) ∧ ∀ c : Fin t,
      (∑ i, if c ∈ R i then (1 : ℕ) else 0) =
        ∑ k : Fin (∑ i, d i), if (offset + (k : ℕ)) % t = (c : ℕ) then 1 else 0 := by
  classical
  induction m generalizing offset with
  | zero => exact ⟨fun i => Fin.elim0 i, (by intro i; exact Fin.elim0 i), by simp⟩
  | succ m ih =>
    obtain ⟨S, hS, hScount⟩ := exists_cyclic_interval_set t (d 0) offset ht (hd 0)
    obtain ⟨R, hR, hRcount⟩ := ih (offset + d 0) (fun i => d i.succ) (fun i => hd i.succ)
    refine ⟨Fin.cons S R, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hS
      · exact hR j
    · intro c
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hScount, hRcount]
      conv_rhs =>
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if (offset + k) % t = (c : ℕ) then (1 : ℕ) else 0)
          (∑ i, d i), Fin.sum_univ_succ, Finset.sum_range_add]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if (offset + k) % t = (c : ℕ) then (1 : ℕ) else 0) (d 0),
        Fin.sum_univ_eq_sum_range (fun k : ℕ => if (offset + d 0 + k) % t = (c : ℕ) then (1 : ℕ) else 0) (∑ i : Fin m, d i.succ)]
      simp only [Nat.add_assoc]

/-- Arbitrary row degrees at most t can be realized with all column
loads within one of the mean. -/
theorem exists_balanced_row_sets (t m : ℕ) (ht : 0 < t)
    (d : Fin m → ℕ) (hd : ∀ i, d i ≤ t) :
    ∃ R : Fin m → Finset (Fin t), (∀ i, (R i).card = d i) ∧ ∀ c : Fin t,
      abs ((∑ i, if c ∈ R i then (1 : ℕ) else 0 : ℕ) -
        (∑ i, (d i : ℝ)) / t) ≤ 1 := by
  obtain ⟨R, hR, hcount⟩ := exists_cyclic_row_sets t m 0 ht d hd
  refine ⟨R, hR, ?_⟩
  intro c
  rw [hcount]
  have hh := cyclic_prefix_load_discrepancy t (∑ i, d i) ht c
  simpa only [zero_add, Nat.cast_sum] using hh
end BinaryAdjacencyRank
