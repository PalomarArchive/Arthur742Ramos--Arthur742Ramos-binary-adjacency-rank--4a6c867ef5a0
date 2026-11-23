module
public import BinaryAdjacencyRank.UniformCanonicalCellAtoms
public import BinaryAdjacencyRank.ProtectedExceptionBudget
public import BinaryAdjacencyRank.AffineNeighborMeans
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The exact protected-spectrum exceptional center set in every actual
physical cell has exponentially small probability, counting physical repeats. -/
theorem eventually_uniform_canonical_spectral_exceptions (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) (hκ : κ ≤ 1/10) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D),
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      (∑ x : Fin N, if traceLinearForm G (canonicalBankDirection G data.X) x ∈
        (D:Set _).toFinset+data.S then (if x ∈ T then 1/(T.card:ℝ) else 0) else 0) ≤
        Real.exp (-Real.log N/4) := by
  obtain ⟨ZE,hexception⟩ := eventually_atTop.mp eventually_protected_spectrum_exception_budget
  filter_upwards [eventually_uniform_canonical_cell_atoms c₀ C₁ b κ hc₀ hc₀small hC₁ hb hbτ,
    eventually_source_conditioning_dimension b hb,
    eventually_constant_power_margin ZE 0 (99/100) (by norm_num)] with r hatoms hdim hZE
  intro N instN G F scales pattern data hrank hreg D instD instW instDW hDdim hD i α
  classical
  let U := canonicalBankDirection G data.X
  letI : Finite (Module.Dual (ZMod 2) U) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) U) := Fintype.ofFinite _
  let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
  have hzlarge : ZE ≤ Real.log N := by
    have hh : ZE ≤ Real.exp ((99/100:ℝ)*Real.log r) := by simpa only [zero_mul,Real.exp_zero,mul_one] using hZE
    exact hh.trans scales.z_lower_power
  have hDlog := hDdim.trans (hdim _ (Real.log N) pattern.reserve_card_bound scales.z_lower scales.z_lower_power)
  have hrare := protected_single_spectrum_exception_bound
    (fun x : Fin N => if x ∈ T then (1:ℝ)/T.card else 0)
    (traceLinearForm G U) D data.S (Real.exp (-(1/2:ℝ)*Real.log N)) (Real.exp_pos _).le
    (fun L => hatoms N G F scales pattern data hrank hreg D hDdim hD i α L)
  have hscalar := hexception (Real.log N) hzlarge (Module.finrank (ZMod 2) D) data.S.card κ
    hDlog data.spectrum_size hκ
  have hfinal : (((2^Module.finrank (ZMod 2) D)*data.S.card:ℕ):ℝ)*
      Real.exp (-(1/2:ℝ)*Real.log N) ≤ Real.exp (-Real.log N/4) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0:ℝ) < 2)] using hscalar
  convert hrare.trans hfinal using 1 <;> congr!
end BinaryAdjacencyRank
