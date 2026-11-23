module
public import BinaryAdjacencyRank.FiniteConditionalTransport
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A partition of actual physical roles splits the dependent configuration
space exactly, preserving every exposed coordinate and every raw label sum. -/
theorem exists_dependent_configuration_split {S P Q E : Type*}
    [Fintype S] [Fintype P] [Fintype Q] [AddCommMonoid E]
    (X : S → Type*) (e : P ⊕ Q ≃ S) (raw : ∀ s, X s → E) :
    ∃ ec : (∀ s, X s) ≃ (∀ p, X (e (.inl p))) × (∀ q, X (e (.inr q))),
      (∀ x p, (ec x).1 p=x (e (.inl p))) ∧
      (∀ x q, (ec x).2 q=x (e (.inr q))) ∧
      ∀ x, (∑ s, raw s (x s))=
        (∑ p, raw (e (.inl p)) ((ec x).1 p))+
        (∑ q, raw (e (.inr q)) ((ec x).2 q)) := by
  classical
  let ec := (Equiv.piCongrLeft X e).symm.trans (Equiv.sumPiEquivProdPi (fun s => X (e s)))
  have hp (x : ∀ s, X s) (p : P) : (ec x).1 p=x (e (.inl p)) := rfl
  have hq (x : ∀ s, X s) (q : Q) : (ec x).2 q=x (e (.inr q)) := rfl
  refine ⟨ec,hp,hq,?_⟩
  intro x
  simp_rw [hp,hq]
  rw [← e.sum_comp (fun s => raw s (x s)),Fintype.sum_sum_type]

/-- Uniform finite product laws on distinct trace-cell subtypes factor
under the actual dependent coordinate split. -/
theorem dependent_uniform_product_factorization {I : Type*} [Fintype I]
    [DecidableEq I] (X : I → Type*) [∀ i, Fintype (X i)] :
    (1/(Fintype.card (∀ i, X i):ℝ))=∏ i, (1/(Fintype.card (X i):ℝ)) := by
  rw [Fintype.card_pi]
  simp only [Nat.cast_prod,one_div,Finset.prod_inv_distrib]
end BinaryAdjacencyRank
