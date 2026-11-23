module
public import BinaryAdjacencyRank.UniformCanonicalTraceMoments
public import BinaryAdjacencyRank.CanonicalCellEdgeMeans
public section
open scoped Classical BigOperators Pointwise Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Every actual physical trace cell has half-neighbor fractions outside
the exact protected-spectrum exception, with no assumed incidence chart. -/
theorem eventually_uniform_canonical_neighbor_means (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) (canonicalBankDirection G data.X)))
      [Fintype D] [Fintype D.dualCoannihilator]
      [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)],
      (Module.finrank (ZMod 2) D:ℝ) ≤ Fintype.card pattern.Q+136*(r*Real.log r/Real.log N) →
      IsProtected D data.S →
    ∀ (i : ((Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) ⊕ pattern.Q))
      (α : Module.Dual (ZMod 2) D) (v : Fin N),
      traceLinearForm G (canonicalBankDirection G data.X) v ∉ (D:Set _).toFinset+data.S →
      let T := traceCell (canonicalBankRaw G data.X data.a data.ha) (data.B i) D α
      |(((T.filter (fun y => G.Adj v y)).card:ℝ)/T.card)-1/2| ≤
        Real.exp (-sourceFourierScale c₀ C₁ (Real.log N) F/2)/2 := by
  filter_upwards [eventually_uniform_canonical_trace_moments c₀ C₁ b κ 1
    hc₀ hc₀small hC₁ hb hbτ (by norm_num)] with r htrace
  intro N instN G F scales pattern data hrank D instD instW instDW hDdim hD i α v hv
  classical
  obtain ⟨k,E,hE,hklo,hkhi,hblock,hrow,hall⟩ := htrace N G F scales pattern data hrank
  obtain ⟨v₀,hv₀,hsize,hspan,hambient,_⟩ := hall D hDdim hD i α
  apply canonical_trace_cell_neighbor_fraction G pattern data D i α v _ ⟨v₀,hv₀⟩
  apply hambient
  intro h hh
  apply hv
  apply Finset.mem_add.mpr
  refine ⟨h.val,Set.mem_toFinset.mpr h.property,_,hh,?_⟩
  rw [add_left_comm h.val _ h.val,ZModModule.add_self,add_zero]
end BinaryAdjacencyRank
