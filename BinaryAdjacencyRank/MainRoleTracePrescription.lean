module
public import BinaryAdjacencyRank.PrescribedTrace
public import BinaryAdjacencyRank.TraceCells
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every planned main-to-reserve bit can be prescribed simultaneously
on the independent protected reserve forms, using the original positional
banks. This also chooses an actual representative in each trace cell. -/
theorem exists_main_role_trace_prescription {P Q V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : Q → Module.Dual (ZMod 2) E) (hli : LinearIndependent (ZMod 2) L)
    (c : Q → ZMod 2) (bits : Q → P → ZMod 2) (u : V → E) (banks : P → Finset V)
    (hcell : ∀ p α, (traceCell u (banks p)
      (Submodule.span (ZMod 2) (Set.range L)) α).Nonempty) :
    ∃ α : P → Module.Dual (ZMod 2) (Submodule.span (ZMod 2) (Set.range L)),
    ∃ x : P → V,
      (∀ p, x p ∈ traceCell u (banks p) (Submodule.span (ZMod 2) (Set.range L)) (α p)) ∧
      (∀ p, x p ∈ banks p) ∧
      ∀ p v, v ∈ traceCell u (banks p) (Submodule.span (ZMod 2) (Set.range L)) (α p) →
        ∀ q, L q (u v)+c q = bits q p := by
  classical
  choose α hα using fun p : P => exists_prescribed_trace L hli (fun q => bits q p-c q)
  choose x hx using fun p : P => hcell p (α p)
  refine ⟨α,x,hx,(fun p => ((mem_traceCell ..).mp (hx p)).1),?_⟩
  intro p v hv q
  have hh := ((mem_traceCell ..).mp hv).2 ⟨L q,Submodule.subset_span (Set.mem_range_self q)⟩
  rw [hα p q] at hh
  change L q (u v) = bits q p-c q at hh
  rw [hh,sub_add_cancel]
end BinaryAdjacencyRank
