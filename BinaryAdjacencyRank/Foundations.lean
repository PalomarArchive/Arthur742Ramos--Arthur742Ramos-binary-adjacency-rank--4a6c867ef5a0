module

public import BinaryAdjacencyRank.Definitions
public import Mathlib.Tactic

public section

attribute [local instance] Classical.propDecidable

/-! # Foundational lemmas
These results do not assert any of the manuscript's asymptotic bounds.
-/
namespace BinaryAdjacencyRank
open scoped BigOperators

/-- Every induced degree is bounded by the size of the selected vertex set. -/
theorem degreeOn_le_card {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (v : Fin N) : degreeOn G s v ≤ s.card := by
  classical
  exact Finset.card_filter_le _ _

/-- An edgeless selected set is regular, with common degree zero. -/
theorem isRegularOn_of_independent {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (h : ∀ v ∈ s, ∀ w ∈ s, ¬ G.Adj v w) :
    IsRegularOn G s := by
  classical
  refine ⟨0, fun v hv => ?_⟩
  simp only [degreeOn, Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr (fun w hw => h v hv w hw)

/-- A regular selected set contributes its full cardinality to `reg`. -/
theorem card_le_reg {N : ℕ} (G : SimpleGraph (Fin N))
    {s : Finset (Fin N)} (h : IsRegularOn G s) : s.card ≤ reg G := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ s), h⟩)

/-- The maximum is bounded by the order of the ambient graph. -/
theorem reg_le_order {N : ℕ} (G : SimpleGraph (Fin N)) : reg G ≤ N := by
  classical
  apply Finset.sup_le
  intro s hs
  simpa using Finset.card_le_card (Finset.subset_univ s)

/-- The empty graph has a regular induced subgraph of its full order. -/
theorem reg_bot (N : ℕ) : reg (⊥ : SimpleGraph (Fin N)) = N := by
  apply Nat.le_antisymm (reg_le_order _)
  have h : IsRegularOn (⊥ : SimpleGraph (Fin N)) Finset.univ :=
    isRegularOn_of_independent _ _ (by simp)
  simpa using card_le_reg _ h

/-- Complementary induced degrees sum to one less than the selected order. -/
theorem degreeOn_compl_add {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (v : Fin N) (hv : v ∈ s) :
    degreeOn Gᶜ s v + degreeOn G s v + 1 = s.card := by
  classical
  have hG : s.filter (G.Adj v) = (s.erase v).filter (G.Adj v) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨hw, ha⟩
      exact ⟨⟨(G.ne_of_adj ha).symm, hw⟩, ha⟩
    · tauto
  have hC : s.filter (Gᶜ.Adj v) = (s.erase v).filter (fun w => ¬ G.Adj v w) := by
    ext w
    simp [SimpleGraph.compl_adj, and_assoc, and_left_comm, ne_comm]
  have hh := (s.erase v).card_filter_add_card_filter_not (G.Adj v)
  have he := Finset.card_erase_add_one hv
  have hGcard : degreeOn G s v = ((s.erase v).filter (G.Adj v)).card := by
    simpa only [degreeOn, Finset.filter_congr_decidable] using congrArg Finset.card hG
  have hCcard : degreeOn Gᶜ s v = ((s.erase v).filter (fun w => ¬ G.Adj v w)).card := by
    convert congrArg Finset.card hC using 1 <;> unfold degreeOn <;> congr 1
    exact Finset.filter_congr_decidable _ _ _
  omega

/-- Complementation preserves regularity of each selected induced subgraph. -/
theorem isRegularOn_compl_iff {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) : IsRegularOn Gᶜ s ↔ IsRegularOn G s := by
  have forward : ∀ H : SimpleGraph (Fin N), IsRegularOn H s → IsRegularOn Hᶜ s := by
    intro H ⟨k, hk⟩
    refine ⟨s.card - 1 - k, fun v hv => ?_⟩
    have hd := degreeOn_compl_add H s v hv
    rw [hk v hv] at hd
    omega
  exact ⟨fun h => by simpa using forward Gᶜ h, forward G⟩

/-- Complementation preserves the maximum regular induced order. -/
theorem reg_compl {N : ℕ} (G : SimpleGraph (Fin N)) : reg Gᶜ = reg G := by
  classical
  simp only [reg, isRegularOn_compl_iff]

/-- The minimization over diagonal choices has a witness. -/
theorem minimumBinaryRank_attained {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ D : Fin N → ZMod 2,
      (G.adjMatrix (ZMod 2) + Matrix.diagonal D).rank = minimumBinaryRank G := by
  exact Nat.sInf_mem (s := {r : ℕ | ∃ D : Fin N → ZMod 2,
    (G.adjMatrix (ZMod 2) + Matrix.diagonal D).rank = r}) ⟨_, 0, rfl⟩

/-- Choosing the zero diagonal is always an admissible completion. -/
theorem minimumBinaryRank_le_binaryRank {N : ℕ} (G : SimpleGraph (Fin N)) :
    minimumBinaryRank G ≤ binaryRank G := by
  apply Nat.sInf_le
  exact ⟨0, by simp [binaryRank]⟩

/-- Binary adjacency rank cannot exceed the number of vertices. -/
theorem binaryRank_le_order {N : ℕ} (G : SimpleGraph (Fin N)) :
    binaryRank G ≤ N := by
  simpa [binaryRank] using (G.adjMatrix (ZMod 2)).rank_le_card_width

/-- The normalized rank parameter is at least one, even at small orders. -/
theorem one_le_rankFactor (N d : ℕ) : 1 ≤ rankFactor N d := le_max_left _ _

/-- Zero sum of binary labels forces zero binary row sums for any bilinear
adjacency representation. This is the algebraic parity step preceding §2. -/
theorem binary_row_sum_zero {ι E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2) (f : ι → E)
    (s : Finset ι) (hs : ∑ y ∈ s, f y = 0) (x : ι) :
    ∑ y ∈ s, B (f x) (f y) = 0 := by
  rw [← map_sum, hs, map_zero]

/-- The binary adjacency row sum is the induced integer degree reduced mod two. -/
theorem adjacency_sum_eq_degreeOn {N : ℕ} (G : SimpleGraph (Fin N))
    (s : Finset (Fin N)) (v : Fin N) :
    ∑ w ∈ s, G.adjMatrix (ZMod 2) v w = (degreeOn G s v : ZMod 2) := by
  classical
  simp [SimpleGraph.adjMatrix, degreeOn, Finset.sum_boole]

/-- The zero-sum representation therefore supplies an actual degree congruence. -/
theorem degreeOn_eq_zero_mod_two {N : ℕ} {E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (G : SimpleGraph (Fin N)) (B : E →ₗ[ZMod 2] E →ₗ[ZMod 2] ZMod 2)
    (f : Fin N → E)
    (hrep : ∀ x y, G.adjMatrix (ZMod 2) x y = B (f x) (f y))
    (s : Finset (Fin N)) (hs : ∑ y ∈ s, f y = 0) (x : Fin N) :
    (degreeOn G s x : ZMod 2) = 0 := by
  rw [← adjacency_sum_eq_degreeOn]
  simp_rw [hrep]
  exact binary_row_sum_zero B f s hs x

/-- Deterministic zero-sum transfer identity used after rounding in §4.1.
The final coordinate is a distinguished sink; capacities remain separate obligations. -/
theorem zero_sum_transfer {t : ℕ} (u : Fin (t + 1) → ℤ)
    (hu : ∑ i, u i = 0) :
    u = ∑ i : Fin t, u i.castSucc •
      (Pi.single i.castSucc (1 : ℤ) - Pi.single (Fin.last t) 1) := by
  classical
  have hlast : u (Fin.last t) = - ∑ i : Fin t, u i.castSucc := by
    rw [Fin.sum_univ_castSucc] at hu
    omega
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [hlast]
  · simp [Pi.single_apply]

end BinaryAdjacencyRank
