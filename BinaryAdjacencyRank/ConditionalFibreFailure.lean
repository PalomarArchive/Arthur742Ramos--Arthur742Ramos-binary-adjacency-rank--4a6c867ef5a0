module
public import BinaryAdjacencyRank.FibreDiscard
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A uniform conditional failure bound on all good record fibres, plus
the bad-record mass, gives the corresponding unconditional failure bound. -/
theorem finite_record_failure_mass_bound {Ω B : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype B] [DecidableEq B]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (tag : Ω → B) (good : B → Prop) [DecidablePred good]
    (bad : Ω → Prop) [DecidablePred bad] (δ ε : ℝ) (hε : 0 ≤ ε)
    (hbad : (∑ x, if ¬good (tag x) then μ x else 0) ≤ δ)
    (hclass : ∀ b, good b →
      (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x) ≤
        ε*(∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x)) :
    (∑ x, if bad x then μ x else 0) ≤ δ+ε := by
  classical
  let R : B → Finset Ω := fun b => Finset.univ.filter (fun x => tag x = b ∧ good b ∧ bad x)
  have hR (b : B) : (∑ x ∈ R b, μ x) ≤ ε*(∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) := by
    by_cases hb : good b
    · have heq : R b = Finset.univ.filter (fun x => tag x = b ∧ bad x) := by ext x; simp [R,hb]
      rw [heq]
      exact hclass b hb
    · have heq : R b = ∅ := by ext x; simp [R,hb]
      rw [heq,Finset.sum_empty]
      exact mul_nonneg hε (Finset.sum_nonneg (fun x _ => hμ x))
  have hg := record_fibre_discard_mass_bound μ hμ Finset.univ hmass.le tag R ε hε hR
  have hmem (x : Ω) : x ∈ R (tag x) ↔ good (tag x) ∧ bad x := by simp [R]
  simp only [hmem] at hg
  have hpoint (x : Ω) : (if bad x then μ x else 0) ≤
      (if ¬good (tag x) then μ x else 0)+(if good (tag x) ∧ bad x then μ x else 0) := by
    by_cases hc : good (tag x) <;> by_cases hb : bad x <;> simp [hc,hb,hμ x]
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  rw [Finset.sum_add_distrib] at hh
  linarith only [hh,hbad,hg]

/-- Ratio bounds on positive record fibres extend across zero-mass fibres
without any exceptional case in the unconditional integration. -/
theorem record_conditional_ratio_to_mass_bound {Ω B : Type*} [Fintype Ω] [DecidableEq Ω]
    [DecidableEq B] (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (tag : Ω → B)
    (good : B → Prop) (bad : Ω → Prop) [DecidablePred bad] (ε : ℝ)
    (hconditional : ∀ b, good b → 0 < (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) →
      (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x)/
        (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) ≤ ε) :
    ∀ b, good b → (∑ x ∈ Finset.univ.filter (fun x => tag x = b ∧ bad x), μ x) ≤
      ε*(∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) := by
  classical
  intro b hb
  by_cases hm : 0 < (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x)
  · exact (div_le_iff₀ hm).mp (hconditional b hb hm)
  · have hmass : (∑ x ∈ Finset.univ.filter (fun x => tag x = b), μ x) = 0 := by
      exact le_antisymm (le_of_not_gt hm) (Finset.sum_nonneg (fun x _ => hμ x))
    rw [hmass,mul_zero]
    apply le_of_le_of_eq _ hmass
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hx).2.1⟩
    · intro x _ _
      exact hμ x
end BinaryAdjacencyRank
