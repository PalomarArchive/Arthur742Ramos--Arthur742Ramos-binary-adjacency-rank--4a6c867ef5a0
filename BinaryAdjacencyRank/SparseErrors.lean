module

public import BinaryAdjacencyRank.MatrixLemmas
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

public section

open scoped BigOperators Classical
open Finset
namespace BinaryAdjacencyRank

/-- The finite independent-set estimate used in Proposition 7. This proof uses
Turán's theorem on the complement instead of averaging over vertex orders. -/
theorem exists_large_independent_set {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ s : Finset (Fin N), G.IsIndepSet s ∧
      N ^ 2 ≤ s.card * (N + 2 * G.edgeFinset.card) := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  refine ⟨s, hs.isIndepSet, ?_⟩
  by_cases hN : N = 0
  · simp [hN]
  letI : NeZero N := ⟨hN⟩
  have hpos : 0 < G.indepNum := by
    have hI : G.IsIndepSet ({0} : Finset (Fin N)) := by simp
    have hc := hI.card_le_indepNum
    simpa using (Nat.succ_le_iff.mp hc)
  have cf : Gᶜ.CliqueFree (G.indepNum + 1) := by
    intro u hu
    have hi : G.IsNIndepSet (G.indepNum + 1) u := by simpa using hu
    have hc := hi.isIndepSet.card_le_indepNum
    rw [hi.card_eq] at hc
    omega
  have ht := SimpleGraph.mul_turanNumber_le (n := N) (r := G.indepNum)
  have he := cf.card_edgeFinset_le
  simp only [Fintype.card_fin] at he
  have hbound : 2 * G.indepNum * Gᶜ.edgeFinset.card ≤
      (G.indepNum - 1) * N ^ 2 :=
    (Nat.mul_le_mul_left (2 * G.indepNum) he).trans ht
  have hdeg (v : Fin N) : Gᶜ.degree v + G.degree v + 1 = N := by
    have hd := G.degree_lt_card_verts v
    rw [G.degree_compl]
    simp only [Fintype.card_fin] at *
    omega
  have hsum : (∑ v : Fin N, (Gᶜ.degree v + G.degree v + 1)) = ∑ _ : Fin N, N :=
    Finset.sum_congr rfl (fun v _ => hdeg v)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one,
    SimpleGraph.sum_degrees_eq_twice_card_edges] at hsum
  rw [hs.card_eq]
  have hr : G.indepNum - 1 + 1 = G.indepNum := Nat.sub_add_cancel hpos
  nlinarith

/-- The undirected graph recording an error in either orientation of a model. -/
@[expose] noncomputable def errorGraph {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) : SimpleGraph (Fin N) where
  Adj x y := x ≠ y ∧ (A x y ≠ G.adjMatrix (ZMod 2) x y ∨
    A y x ≠ G.adjMatrix (ZMod 2) y x)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

/-- Each undirected error edge is the image of at least one directed error.
Asymmetric models are included, without double-counting an undirected edge. -/
theorem errorGraph_card_edges_le {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) :
    (errorGraph G A).edgeFinset.card ≤ offDiagonalErrors G A := by
  classical
  let E := Finset.univ.filter fun p : Fin N × Fin N =>
    p.1 ≠ p.2 ∧ A p.1 p.2 ≠ G.adjMatrix (ZMod 2) p.1 p.2
  have himage : (errorGraph G A).edgeFinset = E.image (fun p => s(p.1, p.2)) := by
    ext q
    induction q using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨hne, herr | herr⟩
        · exact Finset.mem_image.mpr ⟨(x, y), by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, herr⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(y, x), by exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, herr⟩, Sym2.eq_swap⟩
      · intro h
        obtain ⟨⟨u, v⟩, hE, hq⟩ := Finset.mem_image.mp h
        have hv : u ≠ v ∧ A u v ≠ G.adjMatrix (ZMod 2) u v := by exact (Finset.mem_filter.mp hE).2
        rcases Sym2.eq_iff.mp hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hv.1, Or.inl hv.2⟩
        · exact ⟨hv.1.symm, Or.inr hv.2⟩
  rw [himage]
  exact Finset.card_image_le

/-- Independence in the error graph certifies exact model agreement off the
selected diagonal. -/
theorem model_agrees_on_independent_error_set {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) (s : Finset (Fin N))
    (hi : (errorGraph G A).IsIndepSet s) :
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → A x y = G.adjMatrix (ZMod 2) x y := by
  intro x hx y hy hne
  by_contra h
  exact (((errorGraph G A).isIndepSet_iff).mp hi hx hy hne) ⟨hne, Or.inl h⟩

/-- A binary diagonal has a constant class containing at least half of any
specified finite vertex set. -/
theorem exists_large_constant_diagonal {N : ℕ}
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) (s : Finset (Fin N)) :
    ∃ u : Finset (Fin N), u ⊆ s ∧ s.card ≤ 2 * u.card ∧
      ((∀ x ∈ u, A x x = 0) ∨ (∀ x ∈ u, A x x = 1)) := by
  classical
  let s₀ := s.filter (fun x => A x x = 0)
  let s₁ := s.filter (fun x => A x x ≠ 0)
  have hc : s₀.card + s₁.card = s.card := s.card_filter_add_card_filter_not _
  by_cases h : s₁.card ≤ s₀.card
  · refine ⟨s₀, Finset.filter_subset _ _, by omega, Or.inl ?_⟩
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  · refine ⟨s₁, Finset.filter_subset _ _, by omega, Or.inr ?_⟩
    intro x hx
    have hn := (Finset.mem_filter.mp hx).2
    have hb : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact (hb (A x x)).resolve_left hn

/-- Sparse-error reduction, manuscript Proposition 7, without hypotheses on
the symmetry or diagonal of the model matrix. -/
theorem sparse_error_reduction {N : ℕ} (G : SimpleGraph (Fin N))
    (A : Matrix (Fin N) (Fin N) (ZMod 2)) (d e : ℕ)
    (hrank : A.rank ≤ d) (herrors : offDiagonalErrors G A ≤ e) :
    ∃ s : Finset (Fin N),
      (N : ℝ) ^ (2 : ℕ) / (2 * (N : ℝ) + 4 * (e : ℝ)) ≤ (s.card : ℝ) ∧
      (binaryRankOn G s ≤ d + 1 ∨ binaryRankOn Gᶜ s ≤ d + 1) := by
  classical
  obtain ⟨s, hi, hs⟩ := exists_large_independent_set (errorGraph G A)
  obtain ⟨u, hu, hcard, hdiag⟩ := exists_large_constant_diagonal A s
  refine ⟨u, ?_, ?_⟩
  · have herr : (errorGraph G A).edgeFinset.card ≤ e :=
      (errorGraph_card_edges_le G A).trans herrors
    have hnat : N ^ 2 ≤ u.card * (2 * N + 4 * e) := by
      have hmono := Nat.mul_le_mul_left s.card (Nat.add_le_add_left (Nat.mul_le_mul_left 2 herr) N)
      nlinarith
    by_cases hden : (2 * (N : ℝ) + 4 * (e : ℝ)) = 0
    · simp [hden]
    · apply (div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm hden))).mpr
      exact_mod_cast hnat
  · have hoff := model_agrees_on_independent_error_set G A s hi
    have huoff : ∀ x ∈ u, ∀ y ∈ u, x ≠ y → A x y = G.adjMatrix (ZMod 2) x y :=
      fun x hx y hy => hoff x (hu hx) y (hu hy)
    rcases hdiag with hzero | hone
    · exact Or.inl ((rankOn_le_model_rank_of_diag_zero G A u huoff hzero).trans
        (hrank.trans (Nat.le_succ d)))
    · exact Or.inr ((rankOn_compl_le_model_rank_add_one_of_diag_one G A u huoff hone).trans
        (Nat.add_le_add_right hrank 1))

/-- The diagonal-completion reduction used at the start of Corollary 8.
At least half the vertices support either the graph or its complement with
adjacency rank at most the minimum binary rank plus one. -/
theorem minimum_binary_rank_reduction {N : ℕ} (G : SimpleGraph (Fin N)) :
    ∃ s : Finset (Fin N), N ≤ 2 * s.card ∧
      (binaryRankOn G s ≤ minimumBinaryRank G + 1 ∨
       binaryRankOn Gᶜ s ≤ minimumBinaryRank G + 1) := by
  classical
  obtain ⟨D, hD⟩ := minimumBinaryRank_attained G
  let A := G.adjMatrix (ZMod 2) + Matrix.diagonal D
  obtain ⟨s, _, hcard, hdiag⟩ := exists_large_constant_diagonal A Finset.univ
  refine ⟨s, by simpa using hcard, ?_⟩
  have hoff : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → A x y = G.adjMatrix (ZMod 2) x y := by
    intro x _ y _ hne
    simp [A, Matrix.add_apply, Matrix.diagonal_apply, hne]
  rcases hdiag with hzero | hone
  · exact Or.inl ((rankOn_le_model_rank_of_diag_zero G A s hoff hzero).trans
      (by simpa [A, hD] using Nat.le_succ (minimumBinaryRank G)))
  · exact Or.inr (by simpa [A, hD] using
      rankOn_compl_le_model_rank_add_one_of_diag_one G A s hoff hone)

end BinaryAdjacencyRank
