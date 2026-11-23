module

public import BinaryAdjacencyRank.TraceCellCounting

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Enough physical vertices in a prescribed trace cell provide the next
independent protected row, even when row labels repeat. -/
theorem exists_protected_trace_row {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [FiniteDimensional (ZMod 2) E] (u : V → E) (R : V → Module.Dual (ZMod 2) E)
    (B : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (M : ℕ)
    (hfiber : ∀ L, (B.filter (fun v => R v = L)).card ≤ M)
    (hlarge : M * (Fintype.card D * S.card ^ 2) < (traceCell u B D α).card) :
    ∃ v ∈ traceCell u B D α, R v ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ (R v)) S := by
  have hsub : traceCell u B D α ⊆ B := fun v hv => (mem_traceCell u B D α v).mp hv |>.1
  have hf (L : Module.Dual (ZMod 2) E) :
      ((traceCell u B D α).filter (fun v => R v = L)).card ≤ M :=
    (Finset.card_le_card (Finset.filter_subset_filter (fun v => R v = L) hsub)).trans (hfiber L)
  obtain ⟨v, hv, hnot, hprot, _⟩ := exists_protected_row_extension R (traceCell u B D α)
    D S hD hS M hf hlarge
  exact ⟨v, hv, hnot, hprot⟩

/-- The trace mass expansion turns a bank-level real cardinality budget
into the physical choice required by the reserve induction. -/
theorem exists_protected_trace_row_of_mass_budget {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (u : V → E) (R : V → Module.Dual (ZMod 2) E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (M : ℕ) (ε : ℝ)
    (hfiber : ∀ L, (B.filter (fun v => R v = L)).card ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell u B D α).card / B.card - 1| ≤ ε)
    (hbudget : ((M * (Fintype.card D * S.card ^ 2) * Fintype.card D : ℕ) : ℝ) <
      (1 - ε) * (B.card : ℝ)) :
    ∃ v ∈ traceCell u B D α, R v ∉ D ∧ IsProtected (D ⊔ (ZMod 2) ∙ (R v)) S := by
  have hlower := traceCell_card_lower u B hB D α ε hmass
  have hreal := hbudget.trans_le hlower
  have hnat : M * (Fintype.card D * S.card ^ 2) * Fintype.card D <
      Fintype.card D * (traceCell u B D α).card := by
    exact_mod_cast hreal
  have hnat' : M * (Fintype.card D * S.card ^ 2) * Fintype.card D <
      (traceCell u B D α).card * Fintype.card D := by simpa only [Nat.mul_comm] using hnat
  exact exists_protected_trace_row u R B D S hD hS α M hfiber (Nat.lt_of_mul_lt_mul_right hnat')

end BinaryAdjacencyRank
