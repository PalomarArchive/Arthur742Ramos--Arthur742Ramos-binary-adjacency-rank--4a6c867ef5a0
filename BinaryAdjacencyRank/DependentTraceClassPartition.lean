module
public import BinaryAdjacencyRank.DisjointClassFailureIntegration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Terminal classes and their class-dependent row-trace tags form one
finite disjoint partition on the actual valid configurations. No entropy
bound for the trace tags is needed when averaging conditional estimates. -/
theorem dependent_trace_class_partition {Ω X K : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] {Y : K → Type*} [∀ k, Fintype (Y k)]
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (tag : ∀ k, X → Y k) (valid : Ω → X → Prop) :
    let A : (Σ k, Y k) → Finset (Ω × X) := fun a => Finset.univ.filter
      (fun p => p.1 ∈ S a.1 ∧ tag a.1 p.2=a.2 ∧ valid p.1 p.2)
    Pairwise (fun a b => Disjoint (A a) (A b)) ∧
      ∀ p : Ω × X, p ∈ Finset.univ.biUnion A ↔ (∃ k, p.1 ∈ S k) ∧ valid p.1 p.2 := by
  classical
  dsimp only
  let A : (Σ k, Y k) → Finset (Ω × X) := fun a => Finset.univ.filter
    (fun p => p.1 ∈ S a.1 ∧ tag a.1 p.2=a.2 ∧ valid p.1 p.2)
  constructor
  · rintro ⟨k,γ⟩ ⟨l,η⟩ hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and] at hp hq
    by_cases hkl : k=l
    · subst l
      have hγη : γ=η := hp.2.1.symm.trans hq.2.1
      exact hne (congrArg (Sigma.mk k) hγη)
    · exact (Finset.disjoint_left.mp (hS hkl)) hp.1 hq.1
  · intro p
    rw [Finset.mem_biUnion]
    simp only [Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨k,γ⟩,hp⟩
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and] at hp
      exact ⟨⟨k,hp.1⟩,hp.2.2⟩
    · rintro ⟨⟨k,hk⟩,hv⟩
      exact ⟨⟨k,tag k p.2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,rfl,hv⟩⟩
end BinaryAdjacencyRank
