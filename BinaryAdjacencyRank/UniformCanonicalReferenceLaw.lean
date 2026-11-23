module
public import BinaryAdjacencyRank.CanonicalReferenceLaw
public import BinaryAdjacencyRank.CanonicalPhysicalReferenceTarget
public import BinaryAdjacencyRank.UniformCanonicalTraceMoments
public import BinaryAdjacencyRank.SourceUniformReferenceMarginals
public import BinaryAdjacencyRank.IntrinsicCellAnalyticData
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

/-- The actual completed physical graph has a normalized zero-sum
reference law. All injected exposures leaving one ordinary group have the
same polynomially accurate product marginal, under this single law. -/
theorem eventually_uniform_canonical_reference_law (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
      (canonicalReferenceValid data).Nonempty ∧
      (∑ x, canonicalReferenceLaw data x)=1 ∧
      ∀ {P : Type} [Fintype P]
        (p : P ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
        scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card P →
      ∀ ω : ∀ a, canonicalMainCell data (p a),
        (1-4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, canonicalMainCell data (p a)):ℝ)) ≤
          (∑ x, if (fun a => x (p a))=ω then canonicalReferenceLaw data x else 0) ∧
        (∑ x, if (fun a => x (p a))=ω then canonicalReferenceLaw data x else 0) ≤
          (1+4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, canonicalMainCell data (p a)):ℝ)) := by
  filter_upwards [eventually_uniform_canonical_trace_moments c₀ C₁ b κ (1/10000)
    hc₀ hc₀small hC₁ hb hbτ (by norm_num)] with r htrace
  intro N instN G F scales pattern data hrank
  classical
  let U := canonicalBankDirection G data.X
  let D := canonicalReserveSpan G data.X data.reserve
  let W := D.dualCoannihilator
  letI : Finite (Module.Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  letI : Fintype D := Fintype.ofFinite _
  letI : Fintype W := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) W) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) W) := Fintype.ofFinite _
  obtain ⟨k,E,hE,hklo,hkhi,hblock,hrow,hall⟩ := htrace N G F scales pattern data hrank
  have hDcard : Module.finrank (ZMod 2) D=Fintype.card pattern.Q :=
    finrank_span_eq_card data.reserve_independent
  have hstar : 0 ≤ r*Real.log r/Real.log N :=
    div_nonneg (mul_nonneg scales.r_pos.le (zero_le_one.trans scales.log_r_ge_one))
      (zero_le_one.trans scales.z_ge_one)
  have hDdim : (Module.finrank (ZMod 2) D:ℝ) ≤
      Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) := by rw [hDcard]; linarith only [hstar]
  have hcells (p : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) :=
    hall D hDdim data.reserve_protected (.inl p) (data.α p)
  dsimp only at hcells
  choose base hbase hsize hspan hambient u htranslate hgap hmoment using hcells
  obtain ⟨w,hw⟩ := canonical_physical_reference_target G pattern data base hbase
  let j : W →ₗ[ZMod 2] LabelSpace G := U.subtype.comp W.subtype
  have hj : Function.Injective j := U.subtype_injective.comp W.subtype_injective
  let X := fun p : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell) =>
    ↥(canonicalMainCell data p)
  letI : ∀ p, Nonempty (X p) := fun p => ⟨⟨data.main_base p,data.main_cell p⟩⟩
  let raw : ∀ p, X p → W := fun p x => u p x.val
  have hbudget : E+20*Real.log r ≤ (c₀/F)*(scales.ell:ℝ)/16 := by
    have hlam : 0 < c₀/F := div_pos hc₀ (zero_lt_one.trans_le scales.F_ge_one)
    have hrow' : (E+Real.log r)/(c₀/F) ≤ (1/10000:ℝ)*(scales.ell:ℝ) :=
      le_trans (by linarith only [Real.sqrt_nonneg r]) hrow
    have hh := (div_le_iff₀ hlam).mp hrow'
    have hp := mul_nonneg hlam.le (Nat.cast_nonneg scales.ell)
    nlinarith only [hh,hE,hp]
  have hm (p) : ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X p, binarySign (φ (raw p x)))/(Fintype.card (X p):ℝ)|^(2*2^k) ≤ Real.exp E := by
    change (∑ φ : Module.Dual (ZMod 2) W,
      |binaryFourier (fun x : canonicalMainCell data p => u p x.val) Finset.univ φ|^(2*2^k)) ≤ Real.exp E
    simpa only [binaryFourier_cell_subtype_univ] using hmoment p
  have hg (p) (φ : Module.Dual (ZMod 2) W) (hφ : φ ≠ 0) :
      |(∑ x : X p, binarySign (φ (raw p x)))/(Fintype.card (X p):ℝ)| ≤ 1-(c₀/F)/4 := by
    change |binaryFourier (fun x : canonicalMainCell data p => u p x.val) Finset.univ φ| ≤ 1-(c₀/F)/4
    simpa only [binaryFourier_cell_subtype_univ] using hgap p φ hφ
  have hell : scales.ell ≤ Fintype.card (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) := by
    have hh := Nat.mul_le_mul_right scales.ell (show 1 ≤ scales.g from scales.g_pos)
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega
  have href := source_uniform_reference_marginals X raw (-w) r E (c₀/F) scales.ell k
    scales.log_r_ge_one (div_nonneg hc₀.le (zero_le_one.trans scales.F_ge_one)) hblock hell hbudget hm hg
  have hrowterm (p) (x : X p) : j (raw p x)=vertexLabel G x.val-vertexLabel G (base p) := by
    have hx : x.val ∈ data.X := data.bank_subset (.inl p)
      ((mem_traceCell _ _ _ _ _).mp x.property).1
    have hbx : base p ∈ data.X := data.bank_subset (.inl p)
      ((mem_traceCell _ _ _ _ _).mp (hbase p)).1
    have hh := congrArg Subtype.val (htranslate p x.val x.property)
    have hh' : j (raw p x)=(vertexLabel G x.val-data.a)-(vertexLabel G (base p)-data.a) := by
      change ((u p x.val : U):LabelSpace G) = _
      simpa only [canonicalBankRaw,recenteredLabels,dif_pos hx,dif_pos hbx,Submodule.coe_sub,Submodule.coe_mk] using hh
    rw [hh']
    abel
  have hsum (x : ∀ p, X p) : j (∑ p, raw p (x p))=
      (∑ p, vertexLabel G (x p).val)-(∑ p, vertexLabel G (base p)) := by
    rw [map_sum]
    simp_rw [hrowterm]
    rw [Finset.sum_sub_distrib]
  have hiff (x : ∀ p, X p) : (∑ p, raw p (x p))=(-w) ↔
      (∑ p, vertexLabel G (x p).val)+
        (∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a)))=0 := by
    rw [← hj.eq_iff,hsum,show j (-w)=-(j w) from map_neg j w,hw]
    constructor
    · intro hh
      have hh' : (∑ p, vertexLabel G (x p).val)=
          -(∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a))) := by
        calc
          _ = ((∑ p, vertexLabel G (x p).val)-(∑ p, vertexLabel G (base p)))+
              (∑ p, vertexLabel G (base p)) := by abel
          _ = -((∑ p, vertexLabel G (base p))+
              ∑ a : pattern.R, vertexLabel G (data.reserve (pattern.baseline a)))+
              (∑ p, vertexLabel G (base p)) := by rw [hh]
          _ = _ := by abel
      rw [hh',neg_add_cancel]
    · intro hh
      have hh' := eq_neg_of_add_eq_zero_left hh
      rw [hh']
      abel
  have href' := href
  simp_rw [hiff] at href'
  refine ⟨?_,?_,?_⟩
  · convert href'.1 using 1 <;> congr! <;>
      simp only [canonicalReferenceValid,Finset.mem_filter,Finset.mem_univ,true_and]
  · convert href'.2.1 using 1 <;> congr! <;>
      simp only [canonicalReferenceValid,Finset.mem_filter,Finset.mem_univ,true_and]
  · intro P instP p hp ω
    have hh := href'.2.2 p (by simpa only [Fintype.card_sum,Fintype.card_fin] using hp) ω
    convert hh using 1 <;> congr! <;>
      simp only [canonicalReferenceValid,Finset.mem_filter,Finset.mem_univ,true_and]
end BinaryAdjacencyRank
