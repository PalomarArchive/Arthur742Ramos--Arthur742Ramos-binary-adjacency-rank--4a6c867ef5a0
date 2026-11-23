module
public import BinaryAdjacencyRank.AffineIncidenceConstraints
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Registered affine combinations and the fourth packet record give
one common actual incidence fibre on translated physical row cells. The
translation introduces candidate-specific constants without losing them. -/
theorem translated_cell_common_incidence_constraints {A I J Y V : Type*}
    [Fintype I] [Fintype J] [AddCommGroup V] [Module (ZMod 2) V]
    (cells : I → Finset Y) (raw : Y → V) (center : I → V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (u : I → Y → D.dualCoannihilator)
    (hu : ∀ i y, y ∈ cells i → (u i y:V)=raw y-center i)
    (T : Finset A) (L : A → J → Module.Dual (ZMod 2) V) (c : A → J → ZMod 2)
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (g : (J → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hreg : ∀ a ∈ T, ∀ w ∈ K, (∑ j, w j • (L a j,c a j))=g w)
    (hD : ∀ w ∈ K, (g w).1 ∈ D)
    (v : D.dualCoannihilator) (parity : J → ZMod 2)
    (hparity : ∀ a ∈ T, ∀ j, L a j ((v:V)+∑ i, center i)+
      (Fintype.card I:ZMod 2)*c a j=parity j)
    (x₀ : ∀ i, cells i) (hx₀ : (∑ i, u i (x₀ i).val)=v) (a₀ : A) (ha₀ : a₀ ∈ T) :
    let Mat := fun (x : ∀ i, cells i) a i j => L a j (raw (x i).val)+c a j
    (∀ x a i j, Mat x a i j=L a j (u i (x i).val).val+(L a j (center i)+c a j)) ∧
      ∀ x, (∑ i, u i (x i).val)=v → ∀ a ∈ T,
        (∑ i, Mat x a i)=∑ i, Mat x₀ a₀ i ∧
        ∀ i w, w ∈ K → (∑ j, w j*Mat x a i j)=∑ j, w j*Mat x₀ a₀ i j := by
  dsimp only
  have hraw (x : ∀ i, cells i) (hx : (∑ i, u i (x i).val)=v) :
      (∑ i, raw (x i).val)=(v:V)+∑ i, center i := by
    have hh := congrArg (fun w : D.dualCoannihilator => (w:V)) hx
    simp only [Submodule.coe_sum] at hh
    have ht (i : I) : ((u i (x i).val):V)=raw (x i).val-center i := hu i _ (x i).property
    simp_rw [ht] at hh
    rw [Finset.sum_sub_distrib] at hh
    exact (sub_eq_iff_eq_add).mp hh
  have htest (x : ∀ i, cells i) (i : I) (w : J → ZMod 2) (hw : w ∈ K) :
      (g w).1 (raw (x i).val)=(g w).1 (center i) := by
    have hz := (Submodule.mem_dualCoannihilator (u i (x i).val).val).mp
      (u i (x i).val).property (g w).1 (hD w hw)
    rw [hu i _ (x i).property,map_sub] at hz
    exact sub_eq_zero.mp hz
  constructor
  · intro x a i j
    rw [hu i _ (x i).property,map_sub]
    ring
  · intro x hx a ha
    constructor
    · funext j
      have h₁ := affine_column_parity_from_sum (L a j) (c a j) (fun i => raw (x i).val)
        ((v:V)+∑ i, center i) (hraw x hx)
      have h₂ := affine_column_parity_from_sum (L a₀ j) (c a₀ j) (fun i => raw (x₀ i).val)
        ((v:V)+∑ i, center i) (hraw x₀ hx₀)
      simp only [Finset.sum_apply]
      exact (h₁.trans (hparity a ha j)).trans (h₂.trans (hparity a₀ ha₀ j)).symm
    · intro i w hw
      rw [registered_affine_incidence_identity (L a) (c a) w (g w) (hreg a ha w hw),
        registered_affine_incidence_identity (L a₀) (c a₀) w (g w) (hreg a₀ ha₀ w hw),
        htest x i w hw,htest x₀ i w hw]
end BinaryAdjacencyRank
