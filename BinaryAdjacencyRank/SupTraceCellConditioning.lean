module
public import BinaryAdjacencyRank.TraceCells
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Fixing both trace restrictions is exactly fixing the restriction to
the sum of the two form spaces. -/
theorem restricted_evaluation_sup_eq_iff {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) (x y : E) :
    restrictedEvaluation (D ⊔ H) x = restrictedEvaluation (D ⊔ H) y ↔
      restrictedEvaluation D x = restrictedEvaluation D y ∧
      restrictedEvaluation H x = restrictedEvaluation H y := by
  constructor
  · intro h
    constructor
    · ext φ
      have hh := congrArg (fun f => f (⟨φ.val,Submodule.mem_sup_left φ.property⟩ : ↥(D ⊔ H))) h
      exact hh
    · ext φ
      have hh := congrArg (fun f => f (⟨φ.val,Submodule.mem_sup_right φ.property⟩ : ↥(D ⊔ H))) h
      exact hh
  · rintro ⟨hD,hH⟩
    ext φ
    obtain ⟨d,hd,h,hh,heq⟩ := Submodule.mem_sup.mp φ.property
    have hd' := congrArg (fun f => f (⟨d,hd⟩ : D)) hD
    have hh' := congrArg (fun f => f (⟨h,hh⟩ : H)) hH
    change φ.val x=φ.val y
    change d x=d y at hd'
    change h x=h y at hh'
    rw [← heq]
    simp only [LinearMap.add_apply,hd',hh']

/-- The additional row traces after terminal registration give the
actual trace cell for the enlarged protected space, rather than a second
unrelated conditioning. Any physical witness fixes the combined trace. -/
theorem trace_cell_sup_eq_intersection {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : Finset V) (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (β : Module.Dual (ZMod 2) H) (x₀ : V)
    (hD : x₀ ∈ traceCell f B D α) (hH : x₀ ∈ traceCell f B H β) :
    traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀)) =
      traceCell f B D α ∩ traceCell f B H β := by
  classical
  have hα : restrictedEvaluation D (f x₀)=α := by
    ext φ
    exact ((mem_traceCell ..).mp hD).2 φ
  have hβ : restrictedEvaluation H (f x₀)=β := by
    ext φ
    exact ((mem_traceCell ..).mp hH).2 φ
  ext x
  simp only [traceCell,Finset.mem_filter,Finset.mem_inter,restricted_evaluation_sup_eq_iff]
  rw [hα,hβ]
  tauto

/-- The actual physical subtype obtained by fixing the additional traces
is equivalent to the enlarged trace cell, with its physical vertex retained. -/
theorem exists_additional_trace_cell_equiv {V E : Type*}
    [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (B : Finset V) (D H : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (β : Module.Dual (ZMod 2) H) (x₀ : V)
    (hD : x₀ ∈ traceCell f B D α) (hH : x₀ ∈ traceCell f B H β) :
    ∃ e : {x : traceCell f B D α // restrictedEvaluation H (f x.val)=β} ≃
        traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀)),
      ∀ x, (e x).val=x.val.val := by
  classical
  let T := traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀))
  have heq := trace_cell_sup_eq_intersection f B D H α β x₀ hD hH
  have hsplit (y : T) : y.val ∈ traceCell f B D α ∧ y.val ∈ traceCell f B H β := by
    have hh := y.property
    change y.val ∈ traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀)) at hh
    rw [heq] at hh
    exact Finset.mem_inter.mp hh
  have hjoin (x : {x : traceCell f B D α // restrictedEvaluation H (f x.val)=β}) : x.val.val ∈ T := by
    change x.val.val ∈ traceCell f B (D ⊔ H) (restrictedEvaluation (D ⊔ H) (f x₀))
    rw [heq]
    apply Finset.mem_inter.mpr
    refine ⟨x.val.property,?_⟩
    change x.val.val ∈ B.filter (fun y => restrictedEvaluation H (f y)=β)
    exact Finset.mem_filter.mpr ⟨((mem_traceCell ..).mp x.val.property).1,x.property⟩
  let e : {x : traceCell f B D α // restrictedEvaluation H (f x.val)=β} ≃ T :=
    { toFun := fun x => ⟨x.val.val,hjoin x⟩
      invFun := fun y => ⟨⟨y.val,(hsplit y).1⟩,(Finset.mem_filter.mp (hsplit y).2).2⟩
      left_inv := by intro x; rfl
      right_inv := by intro y; rfl }
  exact ⟨e,fun _ => rfl⟩
end BinaryAdjacencyRank
