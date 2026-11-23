module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Combinatorics.SimpleGraph.Clique

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite diagonal-Ramsey bound, proved on arbitrary vertex subsets to
avoid relabeling induced graphs during the induction. -/
theorem finite_ramsey_power_bound {V : Type*} (G : SimpleGraph V) (a b : ℕ)
    (S : Finset V) (hsize : 2 ^ (a + b) ≤ S.card) :
    (∃ T : Finset V, T ⊆ S ∧ T.card = a + 1 ∧ G.IsClique (T : Set V)) ∨
      (∃ T : Finset V, T ⊆ S ∧ T.card = b + 1 ∧ Gᶜ.IsClique (T : Set V)) := by
  induction a generalizing b S with
  | zero =>
      obtain ⟨v, hv⟩ := Finset.card_pos.mp ((by positivity : 0 < 2 ^ (0 + b)).trans_le hsize)
      exact Or.inl ⟨{v}, by simpa, by simp, by simp⟩
  | succ a ihA =>
      induction b generalizing S with
      | zero =>
          obtain ⟨v, hv⟩ := Finset.card_pos.mp ((by positivity : 0 < 2 ^ (a + 1 + 0)).trans_le hsize)
          exact Or.inr ⟨{v}, by simpa, by simp, by simp⟩
      | succ b ihB =>
          obtain ⟨v, hv⟩ := Finset.card_pos.mp ((by positivity : 0 < 2 ^ (a + 1 + (b + 1))).trans_le hsize)
          let A := (S.erase v).filter (G.Adj v)
          let B := (S.erase v).filter (fun w => ¬ G.Adj v w)
          have hAS : A ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          have hBS : B ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
          have hvA : v ∉ A := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hvB : v ∉ B := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
          have hsum : A.card + B.card + 1 = S.card := by
            have hh := (S.erase v).card_filter_add_card_filter_not (G.Adj v)
            have he := Finset.card_erase_add_one hv
            change A.card + B.card = (S.erase v).card at hh
            omega
          have hpow : 2 ^ (a + 1 + (b + 1)) = 2 * 2 ^ (a + b + 1) := by
            have he : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
            rw [he, Nat.pow_succ, Nat.mul_comm]
          rw [hpow] at hsize
          by_cases hA : 2 ^ (a + b + 1) ≤ A.card
          · rcases ihA (b + 1) A (by simpa only [Nat.add_assoc] using hA) with h | h
            · obtain ⟨T, hTA, hTcard, hTclique⟩ := h
              have hvT : v ∉ T := fun h => hvA (hTA h)
              refine Or.inl ⟨insert v T, Finset.insert_subset_iff.mpr ⟨hv, hTA.trans hAS⟩, ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvT, hTcard]
              · rw [Finset.coe_insert]
                exact hTclique.insert (fun w hw _ => (Finset.mem_filter.mp (hTA hw)).2)
            · obtain ⟨T, hTA, hTcard, hTclique⟩ := h
              exact Or.inr ⟨T, hTA.trans hAS, hTcard, hTclique⟩
          · have hB : 2 ^ (a + b + 1) ≤ B.card := by omega
            rcases ihB B (by simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hB) with h | h
            · obtain ⟨T, hTB, hTcard, hTclique⟩ := h
              exact Or.inl ⟨T, hTB.trans hBS, hTcard, hTclique⟩
            · obtain ⟨T, hTB, hTcard, hTclique⟩ := h
              have hvT : v ∉ T := fun h => hvB (hTB h)
              refine Or.inr ⟨insert v T, Finset.insert_subset_iff.mpr ⟨hv, hTB.trans hBS⟩, ?_, ?_⟩
              · rw [Finset.card_insert_of_notMem hvT, hTcard]
              · rw [Finset.coe_insert]
                apply hTclique.insert
                intro w hw hne
                exact (SimpleGraph.compl_adj G v w).mpr ⟨hne, (Finset.mem_filter.mp (hTB hw)).2⟩

/-- Every clique induces a regular subgraph. -/
theorem isRegularOn_of_clique {N : ℕ} (G : SimpleGraph (Fin N)) (S : Finset (Fin N))
    (hS : G.IsClique (S : Set (Fin N))) : IsRegularOn G S := by
  apply (isRegularOn_compl_iff G S).mp
  apply isRegularOn_of_independent Gᶜ S
  intro v hv w hw hcomp
  obtain ⟨hne, hnot⟩ := (SimpleGraph.compl_adj G v w).mp hcomp
  exact hnot (hS hv hw hne)

/-- The diagonal Ramsey estimate forces N < 4^reg(G). -/
theorem order_lt_four_pow_reg {N : ℕ} (G : SimpleGraph (Fin N)) : N < 4 ^ reg G := by
  by_contra! hN
  have hpow : 2 ^ (reg G + reg G) = 4 ^ reg G := by
    rw [Nat.pow_add, ← Nat.mul_pow]
  have hsize : 2 ^ (reg G + reg G) ≤ (Finset.univ : Finset (Fin N)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin, hpow] using hN
  rcases finite_ramsey_power_bound G (reg G) (reg G) Finset.univ hsize with h | h
  · obtain ⟨T, _, hTcard, hTclique⟩ := h
    have hh := card_le_reg G (isRegularOn_of_clique G T hTclique)
    omega
  · obtain ⟨T, _, hTcard, hTclique⟩ := h
    have hh := card_le_reg Gᶜ (isRegularOn_of_clique Gᶜ T hTclique)
    rw [reg_compl] at hh
    omega

/-- The literal natural-logarithm estimate (1.1) in the manuscript. -/
theorem log_order_le_log_four_mul_reg {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N)) :
    Real.log N ≤ Real.log 4 * reg G := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hbound : (N : ℝ) ≤ (4 : ℝ) ^ reg G := by exact_mod_cast (order_lt_four_pow_reg G).le
  have hh := Real.log_le_log hN hbound
  rw [Real.log_pow] at hh
  nlinarith only [hh]

end BinaryAdjacencyRank
