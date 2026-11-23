module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Repeated extraction of positive terminal classes gives a disjoint
cover with one final remainder of mass below the global threshold. -/
theorem finite_terminal_class_peeling {Ω C : Type*} [DecidableEq Ω]
    (μ : Ω → ℝ) (q ℓ : ℝ) (hℓ : 0 < ℓ) (P : C → Finset Ω → Prop) (S : Finset Ω) :
    (∀ A ⊆ S, q ≤ (∑ x ∈ A, μ x) →
      ∃ (c : C) (T : Finset Ω), T ⊆ A ∧ P c T ∧ ℓ ≤ ∑ x ∈ T, μ x) →
    ∃ (R : Finset Ω) (L : List (C × Finset Ω)),
      R ⊆ S ∧ (∑ x ∈ R, μ x) < q ∧
      (∀ t ∈ L, t.2 ⊆ S ∧ P t.1 t.2 ∧ ℓ ≤ ∑ x ∈ t.2, μ x) ∧
      L.Pairwise (fun t u => Disjoint t.2 u.2) ∧
      (∀ t ∈ L, Disjoint R t.2) ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2 := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih =>
    intro hfind
    by_cases hsmall : (∑ x ∈ S, μ x) < q
    · refine ⟨S, [], Finset.Subset.refl _, hsmall, by simp, by simp, by simp, ?_⟩
      exact fun x hx => Or.inl hx
    obtain ⟨c, T, hTsub, hP, hmass⟩ := hfind S (Finset.Subset.refl _) (le_of_not_gt hsmall)
    have hTpos : 0 < ∑ x ∈ T, μ x := hℓ.trans_le hmass
    have hTne : T.Nonempty := by
      by_contra h
      have ht : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [ht, Finset.sum_empty] at hTpos
      exact lt_irrefl 0 hTpos
    let S' := S \ T
    have hS' : S' ⊂ S := Finset.sdiff_ssubset hTsub hTne
    have hST : S' ⊆ S := Finset.sdiff_subset
    obtain ⟨R, L, hR, hsmallR, hL, hpair, hdisj, hcover⟩ := ih S' hS'
      (fun A hA hm => hfind A (hA.trans hST) hm)
    have hTD : Disjoint T S' := Finset.disjoint_left.mpr
      (fun x hxT hxS => (Finset.mem_sdiff.mp hxS).2 hxT)
    refine ⟨R, (c, T) :: L, hR.trans hST, hsmallR, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t; exact ⟨hTsub, hP, hmass⟩
      · obtain ⟨htS, htP, htm⟩ := hL t ht
        exact ⟨htS.trans hST, htP, htm⟩
    · exact List.pairwise_cons.mpr ⟨fun t ht => hTD.mono_right (hL t ht).1, hpair⟩
    · intro t ht
      rcases List.mem_cons.mp ht with ht | ht
      · subst t; exact hTD.symm.mono_left hR
      · exact hdisj t ht
    · intro x hx
      by_cases hxT : x ∈ T
      · exact Or.inr ⟨(c, T), by simp, hxT⟩
      · rcases hcover x (Finset.mem_sdiff.mpr ⟨hx, hxT⟩) with hr | ⟨t, ht, hxt⟩
        · exact Or.inl hr
        · exact Or.inr ⟨t, List.mem_cons_of_mem _ ht, hxt⟩
end BinaryAdjacencyRank
