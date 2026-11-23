module
public import BinaryAdjacencyRank.CanonicalReserveData
public import BinaryAdjacencyRank.SourcePhysicalRoleBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The source completed reserve is installed in one canonical affine
restriction and its one bank partition. All original mass, gap, spectrum,
multiplicity and exact protected-cell data are retained for later sampling. -/
theorem exists_uniform_canonical_reserve_data (c₀ κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hκ : 0 < κ) (hκsmall : κ ≤ 1/10) :
    ∃ C₁ Z₀ : ℝ, 16 ≤ C₁ ∧ 0 < Z₀ ∧
    ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ),
      Z₀ ≤ Real.log N → 1 ≤ F → F^3 ≤ Real.log (Real.log N) →
      (binaryRank G:ℝ) ≤ Real.log N*F → (reg G:ℝ) ≤ (Real.log N)^2 →
    ∀ (r : ℝ) (t h M : ℕ) (pattern : SourceReservePattern r t h M) (b : ℝ),
      4 ≤ r → r ≤ h → ((t+h:ℕ):ℝ) ≤ 3*r → b ≤ 1/10000 →
      Real.exp ((1-b)*Real.log r) ≤ Real.log N →
      Nonempty (CanonicalReserveData G pattern c₀ C₁ κ F) := by
  obtain ⟨C₁,Z₀,hC₁,hZ₀,hsetup⟩ := exists_uniform_physical_graph_setup 4 c₀ κ hc₀ hc₀small hκ hκsmall
  refine ⟨C₁,Z₀,hC₁,hZ₀,?_⟩
  intro N instN G F hz hF hcube hrank hreg r t h M pattern b hr hh hmain hb hzlower
  classical
  have hroles := source_physical_role_budget r (Real.log N) ((t+h:ℕ):ℝ) (Fintype.card pattern.Q) b
    hr hb hzlower hmain pattern.reserve_card_bound
  have hroles' : (Fintype.card ((Fin t ⊕ Fin h) ⊕ pattern.Q):ℝ) ≤ (Real.log N)^4 := by
    simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add] using hroles.1
  have hhpos : 0 < h := by
    have hh' : (0:ℝ) < h := lt_of_lt_of_le (by linarith only [hr] : 0 < r) hh
    exact_mod_cast hh'
  letI : Nonempty ((Fin t ⊕ Fin h) ⊕ pattern.Q) := ⟨Sum.inl (Sum.inr ⟨0,hhpos⟩)⟩
  obtain ⟨X,a,ha,hX,hlarge,hdim,hmass,hgap,hmult,hS,B,hsub,hdisj,hcover,hbank,_,hphysical⟩ :=
    hsetup N G F hz hF hcube hrank hreg (P := Fin t ⊕ Fin h) (Q := pattern.Q) hroles' hroles.2
  obtain ⟨v,hv,hvbank,hli,hprotected,hreserve,α,x₀,hcells,hmainbank,hmainbits⟩ := hphysical pattern.H
  let S := binarySpectrum (canonicalBankRaw G X a ha) X
    (Real.exp (-((c₀/F)*Real.log N*Real.exp (-C₁*F^2))))
  exact ⟨{
    X := X
    X_nonempty := hX
    X_large := hlarge
    a := a
    ha := ha
    S := S
    spectrum_eq := rfl
    dimension_bound := hdim
    affine_mass := hmass
    fourier_gap := hgap
    form_multiplicity := hmult
    spectrum_size := hS
    B := B
    bank_subset := hsub
    bank_disjoint := hdisj
    bank_cover := hcover
    bank_data := hbank
    reserve := v
    reserve_injective := hv
    reserve_bank := hvbank
    reserve_independent := hli
    reserve_protected := hprotected
    reserve_matrix := hreserve
    α := α
    main_base := x₀
    main_cell := hcells
    main_bank := hmainbank
    main_reserve_matrix := hmainbits }⟩
end BinaryAdjacencyRank
