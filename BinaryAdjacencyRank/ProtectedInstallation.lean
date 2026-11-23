module

public import BinaryAdjacencyRank.PrescribedTrace
public import BinaryAdjacencyRank.TraceCells
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Install any finite ordered binary adjacency prescription from physical
banks. The explicit one-position extension hypothesis is supplied by the
trace-cell counting budget; independence and protection persist throughout. -/
theorem exists_protected_installation {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (u : V → E) (R : V → Module.Dual (ZMod 2) E)
    (c : V → ZMod 2) (banks : ℕ → Finset V) (bits : ℕ → ℕ → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) E)) (hS : 0 ∈ S) (n : ℕ)
    (hchoose : ∀ k < n, ∀ D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E),
      Module.finrank (ZMod 2) D = k → IsProtected D S →
      ∀ α : Module.Dual (ZMod 2) D, ∃ v ∈ traceCell u (banks k) D α,
        R v ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ (R v)) S) :
    ∃ v : Fin n → V, (∀ i, v i ∈ banks i.val) ∧
      LinearIndependent (ZMod 2) (fun i => R (v i)) ∧
      IsProtected (Submodule.span (ZMod 2) (Set.range (fun i => R (v i)))) S ∧
      (∀ i j : Fin n, i < j → R (v i) (u (v j)) + c (v i) = bits i.val j.val) := by
  induction n with
  | zero =>
      refine ⟨Fin.elim0, ?_, linearIndependent_empty_type, ?_, ?_⟩
      · intro i; exact Fin.elim0 i
      · simpa using protected_bot S hS
      · intro i; exact Fin.elim0 i
  | succ n ih =>
      obtain ⟨v, hv, hli, hprot, hedge⟩ := ih (fun k hk => hchoose k (by omega))
      let r := fun i : Fin n => R (v i)
      let D := Submodule.span (ZMod 2) (Set.range r)
      have hdim : Module.finrank (ZMod 2) D = n := by
        simpa only [Fintype.card_fin] using finrank_span_eq_card hli
      obtain ⟨α, hα⟩ := exists_prescribed_trace r hli (fun i => bits i.val n - c (v i))
      obtain ⟨w, hw, hindep, hnewprot⟩ := hchoose n (by omega) D hdim hprot α
      have hrow : (fun i : Fin (n + 1) => R (Fin.snoc (α := fun _ => V) v w i)) = Fin.snoc r (R w) := by
        funext i
        cases i using Fin.lastCases <;> simp [r]
      refine ⟨Fin.snoc v w, ?_, ?_, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases
        · simpa using (mem_traceCell u (banks n) D α w).mp hw |>.1
        · simpa using hv _
      · rw [hrow]
        exact hli.finSnoc hindep
      · rw [hrow, Fin.range_snoc, Submodule.span_insert]
        simpa only [D, sup_comm] using hnewprot
      · intro i j hij
        cases j using Fin.lastCases with
        | last =>
            cases i using Fin.lastCases with
            | last => exact False.elim (lt_irrefl _ hij)
            | cast j =>
                simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
                have ht := (mem_traceCell u (banks n) D α w).mp hw |>.2
                have hh := ht ⟨r j, Submodule.subset_span ⟨j, rfl⟩⟩
                rw [hα j] at hh
                change R (v j) (u w) = bits j.val n - c (v j) at hh
                rw [hh, sub_add_cancel]
        | cast j =>
            cases i using Fin.lastCases with
            | last =>
                have hh : n < j.val := hij
                exact False.elim (by have hj := j.isLt; omega)
            | cast i =>
                simpa using hedge i j (by exact hij)

end BinaryAdjacencyRank
