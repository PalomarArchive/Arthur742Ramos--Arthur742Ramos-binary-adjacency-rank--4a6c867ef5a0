module
public import BinaryAdjacencyRank.CoefficientQuotientEvaluation
public import BinaryAdjacencyRank.AffinePhysicalIncidenceChart
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Construct all nominal maps used by replacement from the actual
physical incidence matrices on a terminal class. The quotient pairing,
common affine fibre, candidate offsets and exact matrix decoding are retained. -/
theorem exists_terminal_physical_incidence_chart {C I J V : Type*}
    [DecidableEq C] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    (T : Finset C) (ν : C → ℝ) (hν : ∀ ω, 0 < ν ω → ω ∈ T)
    (f : C → J → Module.Dual (ZMod 2) V)
    (F : C → (J → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω a, F ω a = ∑ j, a j • f ω j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f ω j) ∈ D)
    {X : I → Type*} (rowLabel : ∀ i, X i → D.dualCoannihilator)
    (v : D.dualCoannihilator) (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (M : (∀ i, X i) → C → I → J → ZMod 2) (c : C → I → J → ZMod 2)
    (hphysical : ∀ x ω i j, M x ω i j = f ω j (rowLabel i (x i)).val+c ω i j)
    (ref : I → J → ZMod 2)
    (hcommon : ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ ω ∈ T,
      (∑ i, M x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*M x ω i j) = ∑ j, a j*ref i j) :
    let R := (K.map e.toLinearMap).dualCoannihilator
    ∃ chart : {N : I → J → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j} ≃ sumZeroRowSpace (I := I) (E := R),
    ∃ q : ((J → ZMod 2) ⧸ K) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R,
    ∃ A : C → D.dualCoannihilator →ₗ[ZMod 2] R,
    ∃ G : (∀ i, X i) → C → sumZeroRowSpace (I := I) (E := R),
    ∃ offset : C → sumZeroRowSpace (I := I) (E := R),
      (∀ N i j, ((chart N).val i).val j = N.val i j-ref i j) ∧
      (∀ a x, q (K.mkQ a) x = e a x.val) ∧
      (∀ ω, 0 < ν ω → ∀ x j, (A ω x).val j = f ω j x.val) ∧
      (∀ ω, 0 < ν ω → ∀ a x, q (K.mkQ a) (A ω x) = F ω a x.val) ∧
      (∀ ω, 0 < ν ω → ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ i,
        (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i) ∧
      ∀ ω, 0 < ν ω → ∀ x, (∑ i, rowLabel i (x i)) = v →
        (chart.symm (G x ω)).val = M x ω := by
  classical
  dsimp only
  let R := (K.map e.toLinearMap).dualCoannihilator
  obtain ⟨chart,hchart⟩ := exists_affine_code_row_chart K e he ref
  obtain ⟨q,hq⟩ := exists_coefficient_quotient_duality_with_evaluation e K
  have hmaps (ω : C) (hω : 0 < ν ω) :
      ∃ A : D.dualCoannihilator →ₗ[ZMod 2] R, ∀ x j, (A x).val j = f ω j x.val :=
    exists_protected_incidence_row_map K e he D (f ω) (hregistered ω (hν ω hω))
  let A : C → D.dualCoannihilator →ₗ[ZMod 2] R := fun ω =>
    if hω : 0 < ν ω then (hmaps ω hω).choose else 0
  have hA (ω : C) (hω : 0 < ν ω) : ∀ x j, (A ω x).val j = f ω j x.val := by
    dsimp only [A]
    rw [dif_pos hω]
    exact (hmaps ω hω).choose_spec
  let G : (∀ i, X i) → C → sumZeroRowSpace (I := I) (E := R) := fun x ω =>
    if h : (∑ i, rowLabel i (x i)) = v ∧ 0 < ν ω then
      chart ⟨M x ω,hcommon x h.1 ω (hν ω h.2)⟩ else 0
  let offset : C → sumZeroRowSpace (I := I) (E := R) := fun ω => G x₀ ω
  have hGdef (x : ∀ i, X i) (hx : (∑ i, rowLabel i (x i)) = v) (ω : C) (hω : 0 < ν ω) :
      G x ω = chart ⟨M x ω,hcommon x hx ω (hν ω hω)⟩ := by
    dsimp only [G]
    rw [dif_pos ⟨hx,hω⟩]
  refine ⟨chart,q,A,G,offset,hchart,hq,hA,?_,?_,?_⟩
  · intro ω hω
    exact protected_incidence_coefficient_pairing K e he D (f ω) (F ω) (hF ω) (A ω) (hA ω hω) q hq
  · intro ω hω x hx i
    change (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(G x₀ ω).val i
    rw [hGdef x hx ω hω,hGdef x₀ hx₀ ω hω]
    exact affine_physical_incidence_chart_difference K e ref chart hchart D (f ω) (c ω)
      (fun i => rowLabel i (x i)) (fun i => rowLabel i (x₀ i))
      ⟨M x ω,hcommon x hx ω (hν ω hω)⟩ ⟨M x₀ ω,hcommon x₀ hx₀ ω (hν ω hω)⟩
      (hphysical x ω) (hphysical x₀ ω) (A ω) (hA ω hω) i
  · intro ω hω x hx
    rw [hGdef x hx ω hω]
    exact congrArg Subtype.val (chart.symm_apply_apply ⟨M x ω,hcommon x hx ω (hν ω hω)⟩)
end BinaryAdjacencyRank
