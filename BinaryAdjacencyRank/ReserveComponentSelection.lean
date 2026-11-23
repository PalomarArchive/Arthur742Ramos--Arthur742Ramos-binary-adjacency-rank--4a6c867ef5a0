module
public import BinaryAdjacencyRank.ReserveAmalgamation
public import BinaryAdjacencyRank.IndependentReserveSelection
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Transfer, panel and fixed reserve components combine into one graph
before choices are made. Local selected reserve degrees are preserved and
all local base loads add to the actual common-base graph degree. -/
theorem exists_reserve_component_selection {K B : Type*} [Fintype K] [DecidableEq K]
    [Fintype B] [DecidableEq B] {A C : K → Type*}
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]
    [∀ k, Fintype (C k)] [∀ k, DecidableEq (C k)]
    (H : SimpleGraph B) (G : ∀ k, SimpleGraph (B ⊕ A k))
    (hGbase : ∀ k b b', ¬(G k).Adj (Sum.inl b) (Sum.inl b')) :
    ∃ Γ : SimpleGraph (B ⊕ (Σ k, A k)),
      (∀ x y, Γ.Adj (Sum.inl x) (Sum.inl y) ↔ H.Adj x y) ∧
      ∀ f : ∀ k, C k → A k, (∀ k, Function.Injective (f k)) →
        Function.Injective (Sigma.map id f) ∧
        (∀ k c,
          (Γ.comap (Sum.map id (Sigma.map id f))).degree (Sum.inr ⟨k,c⟩) =
            ((G k).comap (Sum.map id (f k))).degree (Sum.inr c)) ∧
        ∀ b : B, ((Γ.comap (Sum.map id (Sigma.map id f))).degree (Sum.inl b) : ℤ) =
          (H.degree b : ℤ)+∑ k, (((G k).comap (Sum.map id (f k))).degree (Sum.inl b) : ℤ) := by
  classical
  obtain ⟨Γ,hbase,hedge,hsame,hcross,hdegree⟩ := exists_reserve_graph_amalgamation H G
  have hback (k : K) (b : B) (a : A k) :
      Γ.Adj (Sum.inr ⟨k,a⟩) (Sum.inl b) ↔ (G k).Adj (Sum.inr a) (Sum.inl b) :=
    (Γ.adj_comm _ _).trans ((hedge k b a).trans ((G k).adj_comm _ _))
  refine ⟨Γ,hbase,?_⟩
  intro f hf
  let F : (Σ k, C k) → (Σ k, A k) := Sigma.map id f
  have hF (k : K) (c : C k) : F ⟨k,c⟩ = ⟨k,f k c⟩ := rfl
  refine ⟨Function.Injective.sigma_map Function.injective_id hf,?_,?_⟩
  · intro k c
    have hsum : (∑ p : (Σ l, C l),
        if Γ.Adj (Sum.inr (F ⟨k,c⟩)) (Sum.inr (F p)) then (1 : ℕ) else 0) =
        ∑ d : C k, if (G k).Adj (Sum.inr (f k c)) (Sum.inr (f k d)) then (1 : ℕ) else 0 := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single k]
      · apply Finset.sum_congr rfl
        intro d _
        simp only [hF,hsame]
      · intro l _ hl
        apply Finset.sum_eq_zero
        intro d _
        exact if_neg (hcross k l (Ne.symm hl) (f k c) (f l d))
      · intro hh
        exact (hh (Finset.mem_univ k)).elim
    have h₁ := (Γ.comap (Sum.map id F)).degree_eq_sum_if_adj (R := ℕ) (Sum.inr ⟨k,c⟩)
    have h₂ := ((G k).comap (Sum.map id (f k))).degree_eq_sum_if_adj (R := ℕ) (Sum.inr c)
    simp only [Nat.cast_id,Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq] at h₁ h₂
    rw [h₁,h₂,hsum]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    simp only [hF,hback]
  · intro b
    have hlocal (k : K) : (((G k).comap (Sum.map id (f k))).degree (Sum.inl b) : ℤ) =
        ∑ c : C k, if (G k).Adj (Sum.inl b) (Sum.inr (f k c)) then (1 : ℤ) else 0 := by
      have hh := ((G k).comap (Sum.map id (f k))).degree_eq_sum_if_adj (R := ℤ) (Sum.inl b)
      simpa only [Fintype.sum_sum_type,SimpleGraph.comap_adj,Sum.map_inl,Sum.map_inr,id_eq,
        hGbase,ite_false,Finset.sum_const_zero,zero_add] using hh
    have hh := reserve_selection_base_degree_sum Γ H hbase F b
    simp only [Fintype.sum_sigma,hF,hedge] at hh
    have heq : (∑ k, ∑ c : C k, if (G k).Adj (Sum.inl b) (Sum.inr (f k c)) then (1 : ℤ) else 0) =
        ∑ k, (((G k).comap (Sum.map id (f k))).degree (Sum.inl b) : ℤ) :=
      Finset.sum_congr rfl (fun k _ => (hlocal k).symm)
    rw [heq] at hh
    exact hh
end BinaryAdjacencyRank
