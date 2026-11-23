module
public import BinaryAdjacencyRank.AffineCodeRowChart
public import BinaryAdjacencyRank.ProtectedIncidenceRows
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Subtracting two actual affine incidence matrices cancels all constant
bits. The nominal row chart is the physical linear incidence variation
plus its candidate-specific reference offset. -/
theorem affine_physical_incidence_chart_difference {I J V : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (ref : I → J → ZMod 2)
    (chart : {M : I → J → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M i j) = ∑ j, a j*ref i j} ≃
        sumZeroRowSpace (I := I) (E := (K.map e.toLinearMap).dualCoannihilator))
    (hchart : ∀ M i j, ((chart M).val i).val j = M.val i j-ref i j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (L : J → Module.Dual (ZMod 2) V) (c : I → J → ZMod 2)
    (x x₀ : I → D.dualCoannihilator)
    (M N : {M : I → J → ZMod 2 // (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M i j) = ∑ j, a j*ref i j})
    (hM : ∀ i j, M.val i j = L j (x i).val+c i j)
    (hN : ∀ i j, N.val i j = L j (x₀ i).val+c i j)
    (A : D.dualCoannihilator →ₗ[ZMod 2] (K.map e.toLinearMap).dualCoannihilator)
    (hA : ∀ y j, (A y).val j = L j y.val) :
    ∀ i, (chart M).val i = A (x i-x₀ i)+(chart N).val i := by
  intro i
  apply Subtype.ext
  funext j
  change ((chart M).val i).val j = (A (x i-x₀ i)).val j+((chart N).val i).val j
  rw [hchart,hA,hchart,hM,hN,Submodule.coe_sub,map_sub]
  ring
end BinaryAdjacencyRank
