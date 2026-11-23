module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite class can peel all heavy unregistered atoms into disjoint
children, leaving either a small discarded remainder or a terminal class
whose unregistered atom masses are uniformly small. -/
theorem exists_finite_atom_peeling {Ω C A : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : C → Ω → A) (allowed : Set C)
    (α q : ℝ) (hα : 0 < α) (hq : 0 < q) (S : Finset Ω) :
    ∃ (R : Finset Ω) (L : List (C × A × Finset Ω)),
      R ⊆ S ∧ (∀ t ∈ L, t.2.2 ⊆ S) ∧
      L.Pairwise (fun t u => Disjoint t.2.2 u.2.2) ∧
      (∀ t ∈ L, Disjoint R t.2.2) ∧
      (∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2.2) ∧
      (∀ t ∈ L, t.1 ∈ allowed ∧ (∀ x ∈ t.2.2, f t.1 x = t.2.1) ∧
        α * q ≤ ∑ x ∈ t.2.2, μ x) ∧
      ((∑ x ∈ R, μ x) < q ∨
        ∀ c ∈ allowed, ∀ a, (∑ x ∈ R.filter (fun x => f c x = a), μ x) ≤ α * ∑ x ∈ R, μ x) := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih =>
    by_cases hsmall : (∑ x ∈ S, μ x) < q
    · refine ⟨S, [], Finset.Subset.refl _, by simp, by simp, by simp, ?_, by simp, Or.inl hsmall⟩
      exact fun x hx => Or.inl hx
    by_cases hflat : ∀ c ∈ allowed, ∀ a,
        (∑ x ∈ S.filter (fun x => f c x = a), μ x) ≤ α * ∑ x ∈ S, μ x
    · refine ⟨S, [], Finset.Subset.refl _, by simp, by simp, by simp, ?_, by simp, Or.inr hflat⟩
      exact fun x hx => Or.inl hx
    push_neg at hflat
    obtain ⟨c, hc, a, hheavy⟩ := hflat
    let T := S.filter (fun x => f c x = a)
    have hTsub : T ⊆ S := Finset.filter_subset _ _
    have hmass : α * q ≤ ∑ x ∈ T, μ x :=
      (mul_le_mul_of_nonneg_left (le_of_not_gt hsmall) hα.le).trans hheavy.le
    have hTpos : 0 < ∑ x ∈ T, μ x := (mul_pos hα hq).trans_le hmass
    have hTne : T.Nonempty := by
      by_contra h
      have ht : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [ht, Finset.sum_empty] at hTpos
      exact lt_irrefl 0 hTpos
    let S' := S \ T
    have hS' : S' ⊂ S := Finset.sdiff_ssubset hTsub hTne
    obtain ⟨R, L, hR, hL, hpair, hdisj, hcover, hdata, hterm⟩ := ih S' hS'
    have hST : S' ⊆ S := Finset.sdiff_subset
    have hTD : Disjoint T S' := Finset.disjoint_left.mpr
      (fun x hxT hxS => (Finset.mem_sdiff.mp hxS).2 hxT)
    refine ⟨R, (c, a, T) :: L, hR.trans hST, ?_, ?_, ?_, ?_, ?_, hterm⟩
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t; exact hTsub
      · exact (hL t ht).trans hST
    · exact List.pairwise_cons.mpr ⟨fun t ht => hTD.mono_right (hL t ht), hpair⟩
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t; exact hTD.symm.mono_left hR
      · exact hdisj t ht
    · intro x hx
      by_cases hxT : x ∈ T
      · exact Or.inr ⟨(c, a, T), by simp, hxT⟩
      · rcases hcover x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩) with hr | ⟨t, ht, hxt⟩
        · exact Or.inl hr
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hxt⟩
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t
        exact ⟨hc, fun x hx => (Finset.mem_filter.mp hx).2, hmass⟩
      · exact hdata t ht
end BinaryAdjacencyRank
