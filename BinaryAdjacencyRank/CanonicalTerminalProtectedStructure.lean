module
public import BinaryAdjacencyRank.CanonicalReserveData
public import BinaryAdjacencyRank.TerminalSumRecordStructure
public import BinaryAdjacencyRank.BinarySpectrum
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

/-- A genuine original-label sum record and generic affine terminal
class construct the exact protected row-trace extension, including the
all-ones codeword and its literal source dimension. -/
theorem canonical_terminal_sum_record_protected_structure {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F₀ : ℝ} {t h M m : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F₀)
    (hc₀ : 0 < c₀) (hF₀ : 0 < F₀) (hz : 0 < Real.log N) :
    let U := canonicalBankDirection G data.X
    let E := Module.Dual (ZMod 2) U
    ∀ [Fintype E] (p : Fin m → (Fin t ⊕ Fin h)),
    let μ := fun (j : Fin m) (y : Fin N) =>
      if y ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
    ∀ (T : Finset (Fin m → Fin N)) (W : LabelSpace G)
      (F : (Fin m → Fin N) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
      (K : Submodule (ZMod 2) (Fin m → ZMod 2))
      (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2)),
      (∀ ω w, F ω w=∑ j, w j • (traceLinearForm G U (ω j),traceConstant G data.a (ω j))) →
      0 < (∑ ω ∈ T, ∏ j, μ j (ω j)) →
      (∀ ω ∈ T, ∀ w ∈ K, F ω w=g w) →
      (∀ w ∉ K, ∀ a, (∑ ω ∈ T.filter (fun ω => F ω w=a), ∏ j, μ j (ω j)) ≤
        Real.exp (-Real.log N/16)*(∑ ω ∈ T, ∏ j, μ j (ω j))) →
      (∀ ω ∈ T, (∑ j, vertexLabel G (ω j))=W) →
      (∀ ω ∈ T, ∀ w : Fin m → ZMod 2, w ≠ 0 →
        (∑ j, w j • traceLinearForm G U (ω j)) ∉
          (canonicalReserveSpan G data.X data.reserve:Set E).toFinset+data.S+data.S) →
    let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
    let D := canonicalReserveSpan G data.X data.reserve ⊔ H
    (fun _ : Fin m => (1:ZMod 2)) ∈ K ∧
      (∀ ω ∈ T, K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω))=H) ∧
      IsProtected D data.S ∧ Disjoint (canonicalReserveSpan G data.X data.reserve) H ∧
      Module.finrank (ZMod 2) H=Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) D=Fintype.card pattern.Q+Module.finrank (ZMod 2) K ∧
      (∀ w ∈ K, (g w).1 ∈ D) := by
  dsimp only
  intro instE p T W F K g hF hmass hreg hflat hsum hgeneric
  classical
  let U := canonicalBankDirection G data.X
  let E := Module.Dual (ZMod 2) U
  let A : LabelSpace G →ₗ[ZMod 2] (E × ZMod 2) :=
    ((labelForm G).compl₂ U.subtype).prod ((labelForm G).flip data.a)
  let μ := fun (j : Fin m) (y : Fin N) =>
    if y ∈ canonicalMainCell data (p j) then (1:ℝ)/(canonicalMainCell data (p j)).card else 0
  let D₀ := canonicalReserveSpan G data.X data.reserve
  let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
  have hA (y : Fin N) : A (vertexLabel G y)=(traceLinearForm G U y,traceConstant G data.a y) := rfl
  have hF' (ω) (w) : F ω w=∑ j, w j • A (vertexLabel G (ω j)) := by
    simp_rw [hA]
    exact hF ω w
  have hSzero : 0 ∈ data.S := by
    rw [data.spectrum_eq]
    apply zero_mem_binarySpectrum _ _ data.X_nonempty _
    apply Real.exp_le_one_iff.mpr
    have hh : 0 < (c₀/F₀)*Real.log N*Real.exp (-C₁*F₀^2) :=
      mul_pos (mul_pos (div_pos hc₀ hF₀) hz) (Real.exp_pos _)
    linarith only [hh]
  have hα : Real.exp (-Real.log N/16) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hz])
  have hgeneric' (ω) (hω : ω ∈ T) (w) (hw : w ≠ 0) :
      (F ω w).1 ∉ (D₀:Set E).toFinset+data.S+data.S := by
    rw [hF,Prod.fst_sum]
    simp only [Prod.smul_fst]
    exact hgeneric ω hω w hw
  have hh := terminal_sum_record_protected_structure (Ω := Fin N) (V := LabelSpace G) (E := E) m A (vertexLabel G) W T
    (fun ω => ∏ j, μ j (ω j)) hmass F hF' K g hreg
    (Real.exp (-Real.log N/16)) hα (by
      intro w hw a
      have hf := hflat w hw a
      rw [Finset.sum_filter] at hf ⊢
      apply le_of_eq_of_le ?_ hf
      apply Finset.sum_congr rfl
      intro ω _
      split_ifs <;> first | rfl | tauto) hsum D₀ data.S data.reserve_protected hSzero (by
      intro ω hω w hw
      have hf := hgeneric' ω hω w hw
      simp only [Finset.mem_add,Set.mem_toFinset] at hf ⊢
      exact hf)
  dsimp only at hh
  obtain ⟨hones,himage,hprotected,hdisjoint,hdim,hDdim,_⟩ := hh
  have hDcard : Module.finrank (ZMod 2) D₀=Fintype.card pattern.Q :=
    finrank_span_eq_card data.reserve_independent
  refine ⟨hones,himage,hprotected,hdisjoint,hdim,?_,?_⟩
  · rw [hDdim,hDcard]
  · intro w hw
    exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
end BinaryAdjacencyRank
