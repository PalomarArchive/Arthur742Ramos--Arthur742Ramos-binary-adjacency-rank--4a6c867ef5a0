module

public import BinaryAdjacencyRank.ProtectedInstallation
public import BinaryAdjacencyRank.ProtectedTraceChoice

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The physical bank mass and repeated-row fiber bounds supply every
choice in the protected reserve installation, with explicit finite budgets. -/
theorem exists_protected_installation_of_mass_budget {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (u : V → E) (R : V → Module.Dual (ZMod 2) E) (c : V → ZMod 2)
    (banks : ℕ → Finset V) (bits : ℕ → ℕ → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) E)) (hS : 0 ∈ S) (n M : ℕ) (ε : ℕ → ℝ)
    (hbank : ∀ k < n, (banks k).Nonempty)
    (hfiber : ∀ k < n, ∀ L, ((banks k).filter (fun v => R v = L)).card ≤ M)
    (hmass : ∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D,
        |(2 : ℝ) ^ k * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k)
    (hbudget : ∀ k < n,
      ((M * (2 ^ k * S.card ^ 2) * 2 ^ k : ℕ) : ℝ) < (1 - ε k) * ((banks k).card : ℝ)) :
    ∃ v : Fin n → V, (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j : Fin n, i < j → R (v i) (u (v j)) + c (v i) = bits i.val j.val) := by
  apply exists_protected_installation u R c banks bits S hS n
  intro k hk D hdim hD α
  letI : Finite D := Module.finite_of_finite (ZMod 2)
  letI : Fintype D := Fintype.ofFinite D
  have hcard : Fintype.card D = 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := D), ZMod.card, hdim]
  have hcell : |(Fintype.card D : ℝ) * (traceCell u (banks k) D α).card / (banks k).card - 1| ≤ ε k := by
    simpa only [hcard, Nat.cast_pow, Nat.cast_ofNat] using hmass k hk D hdim hD α
  apply exists_protected_trace_row_of_mass_budget u R (banks k) (hbank k hk) D S hD hS α M (ε k)
    (hfiber k hk) hcell
  simpa only [hcard] using hbudget k hk

end BinaryAdjacencyRank
