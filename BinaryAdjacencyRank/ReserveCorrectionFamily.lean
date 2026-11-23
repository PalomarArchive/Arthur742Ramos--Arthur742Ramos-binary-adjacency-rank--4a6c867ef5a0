module
public import BinaryAdjacencyRank.ReserveComponentSelection
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A fixed family of actual reserve components inherits its complete
bounded even-defect correction property after graph amalgamation. Every
selected reserve degree and every ordinary load is preserved. -/
theorem exists_amalgamated_reserve_correction {K I O : Type*}
    [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {A C S : K → Type*} [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (H : SimpleGraph (I ⊕ O)) (G : ∀ k, SimpleGraph ((I ⊕ O) ⊕ A k))
    (hbase : ∀ k x y, ¬(G k).Adj (Sum.inl x) (Sum.inl y))
    (f : ∀ k, S k → C k → A k) (hf : ∀ k s, Function.Injective (f k s))
    (baseline : ∀ k, S k) (d : ℕ) (M : ℝ)
    (hres : ∀ k s a, ((G k).comap (Sum.map id (f k s))).degree (Sum.inr a) = d)
    (hord : ∀ k s o, ((G k).comap (Sum.map id (f k s))).degree (Sum.inl (Sum.inr o)) =
      ((G k).comap (Sum.map id (f k (baseline k)))).degree (Sum.inl (Sum.inr o)))
    (hcorrect : ∀ u : I → ℤ, Even (∑ i, u i) → (∀ i, |(u i : ℝ)| ≤ M) →
      ∃ s : ∀ k, S k, ∀ i, (∑ k,
        ((((G k).comap (Sum.map id (f k (s k)))).degree (Sum.inl (Sum.inl i)) : ℤ)-
        (((G k).comap (Sum.map id (f k (baseline k)))).degree (Sum.inl (Sum.inl i)) : ℤ))) = u i) :
    ∃ Γ : SimpleGraph ((I ⊕ O) ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      (∀ s : ∀ k, S k, Function.Injective (Sigma.map id (fun k => f k (s k)))) ∧
      (∀ (s : ∀ k, S k) k a, (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inr ⟨k,a⟩) = d) ∧
      (∀ (s : ∀ k, S k) o, (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inl (Sum.inr o)) =
        (Γ.comap (Sum.map id (Sigma.map id (fun k => f k (baseline k))))).degree (Sum.inl (Sum.inr o))) ∧
      ∀ u : I → ℤ, Even (∑ i, u i) → (∀ i, |(u i : ℝ)| ≤ M) →
        ∃ s : ∀ k, S k, ∀ i,
          ((Γ.comap (Sum.map id (Sigma.map id (fun k => f k (s k))))).degree (Sum.inl (Sum.inl i)) : ℤ) =
          ((Γ.comap (Sum.map id (Sigma.map id (fun k => f k (baseline k))))).degree (Sum.inl (Sum.inl i)) : ℤ)+u i := by
  classical
  obtain ⟨Γ,hΓbase,hΓsel⟩ := exists_reserve_component_selection (C := C) H G hbase
  have hsel (s : ∀ k, S k) := hΓsel (fun k => f k (s k)) (fun k => hf k (s k))
  refine ⟨Γ,hΓbase,(fun s => (hsel s).1),?_,?_,?_⟩
  · intro s k a
    exact ((hsel s).2.1 k a).trans (hres k (s k) a)
  · intro s o
    have h₁ := (hsel s).2.2 (Sum.inr o)
    have h₂ := (hsel baseline).2.2 (Sum.inr o)
    have hh : (∑ k, (((G k).comap (Sum.map id (f k (s k)))).degree (Sum.inl (Sum.inr o)) : ℤ)) =
        ∑ k, (((G k).comap (Sum.map id (f k (baseline k)))).degree (Sum.inl (Sum.inr o)) : ℤ) := by
      exact Finset.sum_congr rfl (fun k _ => congrArg (fun n : ℕ => (n : ℤ)) (hord k (s k) o))
    rw [hh] at h₁
    exact_mod_cast h₁.trans h₂.symm
  · intro u hu hubound
    obtain ⟨s,hs⟩ := hcorrect u hu hubound
    refine ⟨s,?_⟩
    intro i
    have h₁ := (hsel s).2.2 (Sum.inl i)
    have h₂ := (hsel baseline).2.2 (Sum.inl i)
    have hh := hs i
    rw [Finset.sum_sub_distrib] at hh
    linarith only [h₁,h₂,hh]
end BinaryAdjacencyRank
