module

public import BinaryAdjacencyRank.ProtectedInstallationBudget

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The protected installation realizes an actual prescribed simple graph
when its binary affine row records recover adjacency. The resulting map is
injective because its row forms are linearly independent. -/
theorem exists_protected_graph_embedding {V E : Type*} [Fintype V]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (G : SimpleGraph V) (X : Finset V) (u : V → E) (R : V → Module.Dual (ZMod 2) E)
    (c : V → ZMod 2)
    (hadj : ∀ y x : V, x ∈ X → G.adjMatrix (ZMod 2) y x = R y (u x) + c y)
    (banks : ℕ → Finset V) (S : Finset (Module.Dual (ZMod 2) E)) (hS : 0 ∈ S)
    (n M : ℕ) (H : SimpleGraph (Fin n)) (ε : ℕ → ℝ)
    (hsub : ∀ k < n, banks k ⊆ X) (hbank : ∀ k < n, (banks k).Nonempty)
    (hfiber : ∀ k < n, ∀ L, ((banks k).filter (fun v => R v = L)).card ≤ M)
    (hmass : ∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D,
        |(2 : ℝ) ^ k * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k)
    (hbudget : ∀ k < n,
      ((M * (2 ^ k * S.card ^ 2) * 2 ^ k : ℕ) : ℝ) < (1 - ε k) * ((banks k).card : ℝ)) :
    ∃ v : Fin n → V, Function.Injective v ∧ (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j, G.Adj (v i) (v j) ↔ H.Adj i j) := by
  let bits := fun i j : ℕ => if hi : i < n then
    if hj : j < n then H.adjMatrix (ZMod 2) ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0
  obtain ⟨v, hv, hli, hprot, hedge⟩ := exists_protected_installation_of_mass_budget
    u R c banks bits S hS n M ε hbank hfiber hmass hbudget
  have hbits (i j : Fin n) : bits i.val j.val = H.adjMatrix (ZMod 2) i j := by
    simp only [bits, dif_pos i.isLt, dif_pos j.isLt]
  have hordered (i j : Fin n) (hij : i < j) : G.Adj (v i) (v j) ↔ H.Adj i j := by
    have heq : G.adjMatrix (ZMod 2) (v i) (v j) = H.adjMatrix (ZMod 2) i j := by
      rw [hadj (v i) (v j) (hsub j.val j.isLt (hv j)), hedge i j hij, hbits]
    by_cases hG : G.Adj (v i) (v j) <;> by_cases hH : H.Adj i j
    all_goals first | exact iff_of_true hG hH | exact iff_of_false hG hH |
      (exfalso; simpa [SimpleGraph.adjMatrix_apply, hG, hH] using heq)
  refine ⟨v, (fun i j hij => hli.injective (congrArg R hij)), hv, hli, hprot, ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | hij | hji
  · exact hordered i j hij
  · subst j; simp
  · simpa only [G.adj_comm, H.adj_comm] using hordered j i hji

end BinaryAdjacencyRank
