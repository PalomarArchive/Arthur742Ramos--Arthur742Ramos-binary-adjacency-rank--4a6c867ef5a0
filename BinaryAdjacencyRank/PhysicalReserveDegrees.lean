module
public import BinaryAdjacencyRank.ReserveBaseGraphReplacement
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Exact selected degrees in the actual physical graph split into the
revealed main graph and the one prescribed reserve pattern. This holds for
every later reserve selection and does not constrain main-to-main edges. -/
theorem physical_reserve_degree_decomposition {V P Q C : Type*}
    [Fintype P] [Fintype Q] [Fintype C]
    (G : SimpleGraph V) (H : SimpleGraph (P ⊕ Q))
    (x : P → V) (v : Q → V) (hbase : ∀ p p', ¬H.Adj (Sum.inl p) (Sum.inl p'))
    (hmain : ∀ p q, G.Adj (x p) (v q) ↔ H.Adj (Sum.inl p) (Sum.inr q))
    (hreserve : ∀ q r, G.Adj (v q) (v r) ↔ H.Adj (Sum.inr q) (Sum.inr r)) :
    ∀ s : C → Q,
      (∀ c, (G.comap (Sum.elim x (fun c => v (s c)))).degree (Sum.inr c) =
        (H.comap (Sum.map id s)).degree (Sum.inr c)) ∧
      ∀ p, (G.comap (Sum.elim x (fun c => v (s c)))).degree (Sum.inl p) =
        (G.comap x).degree p+(H.comap (Sum.map id s)).degree (Sum.inl p) := by
  classical
  obtain ⟨K,hKbase,hKmain,hKreserve,hdegrees⟩ := exists_reserve_base_graph_replacement (C := C) H (G.comap x) hbase
  have hback (q : Q) (p : P) : G.Adj (v q) (x p) ↔ H.Adj (Sum.inr q) (Sum.inl p) :=
    (G.adj_comm _ _).trans ((hmain p q).trans (H.adj_comm _ _))
  have hactual : G.comap (Sum.elim x v)=K := by
    ext a b
    cases a with
    | inl p =>
      cases b with
      | inl p' => exact (hKbase p p').symm
      | inr q => exact (hmain p q).trans (hKmain p q).symm
    | inr q =>
      cases b with
      | inl p =>
        exact (hback q p).trans ((K.adj_comm _ _).trans ((hKmain p q).trans (H.adj_comm _ _))).symm
      | inr r => exact (hreserve q r).trans (hKreserve q r).symm
  intro s
  have hselected : G.comap (Sum.elim x (fun c => v (s c)))=K.comap (Sum.map id s) := by
    rw [← hactual,SimpleGraph.comap_comap]
    congr 1
    funext a
    cases a <;> rfl
  have hdegree (a : P ⊕ C) : (G.comap (Sum.elim x (fun c => v (s c)))).degree a =
      (K.comap (Sum.map id s)).degree a := by
    have h₁ := (G.comap (Sum.elim x (fun c => v (s c)))).degree_eq_sum_if_adj (R := ℕ) a
    have h₂ := (K.comap (Sum.map id s)).degree_eq_sum_if_adj (R := ℕ) a
    simp only [Nat.cast_id] at h₁ h₂
    rw [h₁,h₂]
    apply Finset.sum_congr rfl
    intro b _
    have hab : (G.comap (Sum.elim x (fun c => v (s c)))).Adj a b ↔
        (K.comap (Sum.map id s)).Adj a b := Iff.of_eq (congrArg (fun Γ : SimpleGraph (P ⊕ C) => Γ.Adj a b) hselected)
    by_cases h : (G.comap (Sum.elim x (fun c => v (s c)))).Adj a b
    · rw [if_pos h,if_pos (hab.mp h)]
    · rw [if_neg h,if_neg (fun h' => h (hab.mpr h'))]
  exact ⟨fun c => (hdegree _).trans ((hdegrees s).1 c),fun p => (hdegree _).trans ((hdegrees s).2 p)⟩
end BinaryAdjacencyRank
