module
public import BinaryAdjacencyRank.DependentTraceClassPartition
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Integrate all terminal classes and their dependent row-trace
refinements in the normalized reference law. Only the actual candidate
discard and the common conditional row failure are charged. -/
theorem trace_partition_reference_failure_bound {Ω X K : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] {Y : K → Type*} [∀ k, Fintype (Y k)]
    (μ : (Ω × X) → ℝ) (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p=1)
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (tag : ∀ k, X → Y k) (valid : Ω → X → Prop) (bad : (Ω × X) → Prop)
    (hsupport : ∀ p, ¬valid p.1 p.2 → μ p=0) (δ ε : ℝ) (hε : 0 ≤ ε)
    (hdiscard : (∑ p, if ¬∃ k, p.1 ∈ S k then μ p else 0) ≤ δ)
    (hclass : ∀ k γ,
      (∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ valid p.1 p.2 ∧ bad p then μ p else 0) ≤
        ε*(∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ valid p.1 p.2 then μ p else 0)) :
    (∑ p, if bad p then μ p else 0) ≤ δ+ε := by
  classical
  letI : DecidableEq (Ω × X) := Classical.decEq _
  let A : (Σ k, Y k) → Finset (Ω × X) := fun a => Finset.univ.filter
    (fun p => p.1 ∈ S a.1 ∧ tag a.1 p.2=a.2 ∧ valid p.1 p.2)
  have hpair := (dependent_trace_class_partition S hS tag valid).1
  let U := Finset.univ.biUnion A
  have hmem (p : Ω × X) : p ∈ U ↔ (∃ k, p.1 ∈ S k) ∧ valid p.1 p.2 := by
    simp only [U,Finset.mem_biUnion,Finset.mem_univ,true_and,A,Finset.mem_filter]
    constructor
    · rintro ⟨⟨k,γ⟩,hk,_,hv⟩
      exact ⟨⟨k,hk⟩,hv⟩
    · rintro ⟨⟨k,hk⟩,hv⟩
      exact ⟨⟨k,tag k p.2⟩,hk,rfl,hv⟩
  have hout : (∑ p, if p ∉ U then μ p else 0) ≤ δ := by
    apply le_trans (Finset.sum_le_sum (fun p _ => ?_)) hdiscard
    by_cases hv : valid p.1 p.2
    · by_cases hc : ∃ k, p.1 ∈ S k
      · have hp := (hmem p).mpr ⟨hc,hv⟩
        simp only [hp,hc,not_true_eq_false,ite_false,le_refl]
      · have hp : p ∉ U := fun h => hc ((hmem p).mp h).1
        simp only [hp,hc,not_false_eq_true,ite_true,le_refl]
    · simp only [hsupport p hv,ite_self,le_refl]
  apply disjoint_class_failure_mass_bound μ hμ hmass A hpair bad δ ε hε hout
  rintro ⟨k,γ⟩
  convert hclass k γ using 1
  · dsimp only [A]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> first | rfl | tauto
  · apply congrArg (fun t : ℝ => ε*t)
    dsimp only [A]
    rw [Finset.sum_filter]
end BinaryAdjacencyRank
