module
public import BinaryAdjacencyRank.CoefficientDuality
public import BinaryAdjacencyRank.BinaryCharacters
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Ambient coefficient-mask bounds give the full intrinsic Fourier gap of
the translated physical affine bank. Every intrinsic character is extended
and nontriviality excludes the registered coefficient subspace. -/
theorem affine_bank_intrinsic_character_gap {V T : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    [AddCommGroup T] [Module (ZMod 2) T]
    (e : T ≃ₗ[ZMod 2] Module.Dual (ZMod 2) V) (K : Submodule (ZMod 2) T)
    (A : Finset V) (u : V)
    (hA : ∀ x ∈ A, x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    (ρ : ℝ) (hgap : ∀ v, v ∉ K →
      |(∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)| ≤ ρ) :
    ∃ f : A → (K.map e.toLinearMap).dualCoannihilator,
      (∀ x, (f x).val = x.val-u) ∧
      ∀ L : Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator, L ≠ 0 →
        |(∑ x : A, binarySign (L (f x))) / (Fintype.card A : ℝ)| ≤ ρ := by
  classical
  let E := (K.map e.toLinearMap).dualCoannihilator
  let f : A → E := fun x => ⟨x.val-u,hA x.val x.property⟩
  refine ⟨f,fun _ => rfl,?_⟩
  intro L hL
  obtain ⟨L',hL'⟩ := Subspace.dualRestrict_surjective (W := E) L
  let v := e.symm L'
  have heval (x : E) : e v x.val = L x := by
    have hh := congrArg (fun φ : Module.Dual (ZMod 2) E => φ x) hL'
    change L' x.val = L x at hh
    simpa only [v,e.apply_symm_apply] using hh
  have hv : v ∉ K := by
    intro hv
    apply hL
    apply LinearMap.ext
    intro x
    rw [← heval]
    exact (Submodule.mem_dualCoannihilator x.val).mp x.property (e v)
      (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  have hchar (x : A) : L (f x) = e v x.val + e v u := by
    rw [← heval]
    change e v (x.val-u) = _
    rw [ZModModule.sub_eq_add,map_add]
  have hsum : (∑ x : A, binarySign (e v x.val)) = ∑ x ∈ A, binarySign (e v x) := by
    exact Finset.sum_coe_sort A (fun x => binarySign (e v x))
  simp_rw [hchar,binarySign_add]
  rw [← Finset.sum_mul,hsum,Fintype.card_coe]
  have heq : ((∑ x ∈ A, binarySign (e v x)) * binarySign (e v u)) / (A.card : ℝ) =
      ((∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)) * binarySign (e v u) := by ring
  rw [heq,abs_mul,binarySign_abs,mul_one]
  exact hgap v hv
end BinaryAdjacencyRank
