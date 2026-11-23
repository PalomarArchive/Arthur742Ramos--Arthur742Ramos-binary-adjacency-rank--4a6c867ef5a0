module
public import BinaryAdjacencyRank.UniformSlicedSphereGap
public import BinaryAdjacencyRank.AffineBankCharacterTransfer
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
/-- The actual physical affine sphere slice has a full intrinsic Fourier
gap on its translated row space, with no missing ambient characters. -/
theorem central_uniform_sliced_sphere_intrinsic_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧ ∃ f : A → (K.map e.toLinearMap).dualCoannihilator,
      (∀ x, (f x).val = x.val-u) ∧
      ∀ L : Module.Dual (ZMod 2) (K.map e.toLinearMap).dualCoannihilator, L ≠ 0 →
        |(∑ x : A, binarySign (L (f x))) / (Fintype.card A : ℝ)| ≤ 13/16 := by
  classical
  let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
      (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
  have hdec : Real.exp (-Real.log (8/5 : ℝ) * D) ≤ Real.exp (-Real.log (8/5 : ℝ) * R) := by
    have hc : 0 ≤ Real.log (8/5 : ℝ) := Real.log_nonneg (by norm_num)
    have hRD' : (R : ℝ) ≤ D := by exact_mod_cast (show R ≤ D by omega)
    have hh := mul_le_mul_of_nonneg_left hRD' hc
    exact Real.exp_le_exp.mpr (by nlinarith only [hh])
  have hbudgetD : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8/5 : ℝ) * D)) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdec
      (by positivity : 0 ≤ (2 : ℝ) ^ Module.finrank (ZMod 2) K *
        ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I)))
    have hhb : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8/5 : ℝ) * D)) ≤ 1/8 := by
      nlinarith only [hh,hbudget]
    exact hhb.trans (by norm_num)
  obtain ⟨x,hxweight,hxtrace⟩ := central_weight_affine_code_coset_nonempty K hones e he D k
    hn hlo hhi hdistance hbudgetD u hu
  have hxann : x-u ∈ (K.map e.toLinearMap).dualCoannihilator := by
    rw [Submodule.mem_dualCoannihilator]
    intro L hL
    obtain ⟨w,hwK,hw⟩ := Submodule.mem_map.mp hL
    rw [← hw]
    change e w (x-u) = 0
    rw [map_sub,he,he,hxtrace w hwK,sub_self]
  have hAnonempty : A.Nonempty := ⟨x,Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxweight⟩,hxann⟩⟩
  have hA (x : I → ZMod 2) (hx : x ∈ A) : x-u ∈ (K.map e.toLinearMap).dualCoannihilator :=
    (Finset.mem_filter.mp hx).2
  have hgap (v : I → ZMod 2) (hv : v ∉ K) :
      |(∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)| ≤ 13/16 :=
    (central_uniform_sliced_sphere_gap K hones e he D R k hn hlo hhi
      hdistance hRD hRn hbudget u hu v hv).2
  exact ⟨hAnonempty,affine_bank_intrinsic_character_gap e K A u hA (13/16) hgap⟩
end BinaryAdjacencyRank
