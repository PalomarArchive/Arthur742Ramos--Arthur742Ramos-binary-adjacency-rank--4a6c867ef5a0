module
public import BinaryAdjacencyRank.FiniteFibreCountingTransport
public import BinaryAdjacencyRank.TracePartitionFailureIntegration
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Conditional replacement failure on every refined physical row product
integrates to one normalized reference-packet bound. Original packet-sum
records make the row event constant; trace classes incur no counting cost. -/
theorem reference_packet_refined_class_failure_bound {Ω X K V : Type*}
    [Fintype Ω] [Fintype X] [Fintype K] [AddCommGroup V]
    {Γ : K → Type*} [∀ k, Fintype (Γ k)]
    {Row : ∀ k, Γ k → Type*} [∀ k γ, Fintype (Row k γ)]
    (ρ : Ω → ℝ) (hρ : ∀ ω, 0 ≤ ρ ω) (Z : ℝ) (hZ : 0 < Z)
    (f : Ω → V) (g : X → V) (v : V)
    (μ : Ω × X → ℝ)
    (hμ : ∀ p, μ p=if f p.1+g p.2=v then ρ p.1/Z else 0)
    (hmass : ∑ p, μ p=1)
    (S : K → Finset Ω) (hS : Pairwise (fun k l => Disjoint (S k) (S l)))
    (W : K → V) (hrecord : ∀ k ω, ω ∈ S k → f ω=W k)
    (tag : ∀ k, X → Γ k)
    (e : ∀ k γ, {x : X // tag k x=γ} ≃ Row k γ)
    (validRow rowBad : ∀ k γ, Row k γ → Prop) (bad : Ω × X → Prop)
    (hvalid : ∀ k γ (x : {x : X // tag k x=γ}), g x.val=v-W k ↔ validRow k γ (e k γ x))
    (hbad : ∀ k γ (x : {x : X // tag k x=γ}) ω,
      ω ∈ S k → 0 < ρ ω → g x.val=v-W k → bad (ω,x.val) → rowBad k γ (e k γ x))
    (δ ε : ℝ) (hε : 0 ≤ ε)
    (hdiscard : (∑ p, if ¬∃ k, p.1 ∈ S k then μ p else 0) ≤ δ)
    (hrows : ∀ k γ,
      ((Finset.univ.filter (fun z => validRow k γ z ∧ rowBad k γ z)).card:ℝ) ≤
        ε*((Finset.univ.filter (validRow k γ)).card:ℝ)) :
    (∑ p, if bad p then μ p else 0) ≤ δ+ε := by
  classical
  have hμnonneg (p : Ω × X) : 0 ≤ μ p := by
    rw [hμ]
    split_ifs
    · exact div_nonneg (hρ _) hZ.le
    · rfl
  apply trace_partition_reference_failure_bound μ hμnonneg hmass S hS tag
    (fun ω x => f ω+g x=v) bad (fun p hp => by rw [hμ,if_neg hp]) δ ε hε hdiscard
  intro k γ
  let RB : X → Prop := fun x => ∃ ω, ω ∈ S k ∧ 0 < ρ ω ∧ bad (ω,x)
  letI : DecidablePred RB := fun x => Classical.propDecidable (RB x)
  have hrowsX := finite_fibre_equiv_failure_bound (fun x => tag k x=γ)
    (fun x => g x=v-W k) RB (e k γ) (validRow k γ) (rowBad k γ) ε (hvalid k γ)
    (by
      intro x hx hb
      obtain ⟨ω,hω,hρ,hbad'⟩ := hb
      exact hbad k γ x ω hω hρ hx hbad') (hrows k γ)
  have hrowcount :
      (((Finset.univ.filter (fun x => g x=v-W k ∧ tag k x=γ)).filter RB).card:ℝ) ≤
        ε*((Finset.univ.filter (fun x => g x=v-W k ∧ tag k x=γ)).card:ℝ) := by
    have hA : Finset.univ.filter (fun x => g x=v-W k ∧ tag k x=γ)=
        Finset.univ.filter (fun x => tag k x=γ ∧ g x=v-W k) := by ext x; simp only [Finset.mem_filter,Finset.mem_univ,true_and,and_comm]
    have hB : (Finset.univ.filter (fun x => g x=v-W k ∧ tag k x=γ)).filter RB=
        Finset.univ.filter (fun x => tag k x=γ ∧ g x=v-W k ∧ RB x) := by
      ext x
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      tauto
    rw [hB,hA]
    exact hrowsX
  have hbase := sum_record_trace_row_failure_bound ρ hρ (S k) f g (W k) v
    (fun x => tag k x=γ) RB (fun ω x => bad (ω,x)) (hrecord k) ε
    (fun ω hω hpos x _ hb => ⟨ω,hω,hpos,hb⟩) hrowcount
  have hleft : (∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ f p.1+g p.2=v ∧ bad p then μ p else 0)=
      (∑ p : Ω × X, if p.1 ∈ S k ∧ f p.1+g p.2=v ∧ tag k p.2=γ ∧ bad p then ρ p.1 else 0)/Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    rw [hμ]
    split_ifs <;> (try simp only [zero_div]) <;> tauto
  have hright : (∑ p : Ω × X, if p.1 ∈ S k ∧ tag k p.2=γ ∧ f p.1+g p.2=v then μ p else 0)=
      (∑ p : Ω × X, if p.1 ∈ S k ∧ f p.1+g p.2=v ∧ tag k p.2=γ then ρ p.1 else 0)/Z := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    rw [hμ]
    split_ifs <;> (try simp only [zero_div]) <;> tauto
  rw [hleft,hright]
  have hh := div_le_div_of_nonneg_right hbase hZ.le
  simpa only [mul_div_assoc] using hh
end BinaryAdjacencyRank
