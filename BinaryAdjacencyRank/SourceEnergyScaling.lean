module
public import BinaryAdjacencyRank.DyadicScaleEnergy
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal dyadic energy estimate has the polynomial/Fourier form
used in Section 6 after division by the source spectral gap. -/
theorem source_dyadic_energy_scaling (c F z n b L E A : ℝ)
    (hc : 0 < c) (hF : 1 ≤ F) (hz : 0 ≤ z) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (hb : b ≤ n+2) (hA₀ : 0 ≤ A)
    (hAexp : Real.exp 1/c ≤ A) (hAconst : 120002/c^2 ≤ A) (hAgap : 1/c ≤ A)
    (henergy : E ≤ Real.exp 1*(z*F)*Real.exp (-(c/F)*L/240000)+(b+120000)/(c/F)) :
    (E+L)/(c/F) ≤ A*(z*F^2*Real.exp (-(c/240000)*L/F)+(n+L+1)*F^2) := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < c/F := div_pos hc hFpos
  have hdecay : -(c/F)*L/240000 = -(c/240000)*L/F := by ring
  rw [hdecay] at henergy
  have hplus : E+L ≤ Real.exp 1*(z*F)*Real.exp (-(c/240000)*L/F)+(b+120000)/(c/F)+L := by linarith only [henergy]
  have hscaled := div_le_div_of_nonneg_right hplus hlam.le
  have hid : (Real.exp 1*(z*F)*Real.exp (-(c/240000)*L/F)+(b+120000)/(c/F)+L)/(c/F) =
      (Real.exp 1/c)*(z*F^2*Real.exp (-(c/240000)*L/F))+
      ((b+120000)/c^2+L/(c*F))*F^2 := by field_simp; ring
  rw [hid] at hscaled
  have hmain := mul_le_mul_of_nonneg_right hAexp
    (show 0 ≤ z*F^2*Real.exp (-(c/240000)*L/F) by positivity)
  have hcinv : 1/c^2 ≤ A := by
    have hh : (1:ℝ)/c^2 ≤ 120002/c^2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c)
    exact hh.trans hAconst
  have hbase : (b+120000)/c^2 ≤ A*(n+1) := by
    have hh := div_le_div_of_nonneg_right hb (sq_nonneg c)
    have hsum : b+120000 ≤ n+120002 := by linarith only [hb]
    have hh' := div_le_div_of_nonneg_right hsum (sq_nonneg c)
    have hm := mul_le_mul_of_nonneg_right hcinv hn
    have hid' : (n+120002)/c^2 = n*(1/c^2)+120002/c^2 := by ring
    rw [hid'] at hh'
    nlinarith only [hh',hm,hAconst]
  have hlog : L/(c*F) ≤ A*L := by
    have hh : 1/(c*F) ≤ 1/c := one_div_le_one_div_of_le hc (by nlinarith only [hc,hF])
    have hm := mul_le_mul_of_nonneg_left (hh.trans hAgap) hL
    convert hm using 1 <;> ring
  have hrest := mul_le_mul_of_nonneg_right (add_le_add hbase hlog) (sq_nonneg F)
  nlinarith only [hscaled,hmain,hrest]

/-- One explicit absolute prefactor supplies all coefficient bounds in
the source dyadic rescaling, for any fixed positive spectral constant. -/
theorem source_energy_prefactor_bounds (c : ℝ) (hc : 0 < c) :
    let A := Real.exp 1/c+120002/c^2+1/c
    0 < A ∧ Real.exp 1/c ≤ A ∧ 120002/c^2 ≤ A ∧ 1/c ≤ A := by
  dsimp only
  have h₁ : 0 < Real.exp 1/c := div_pos (Real.exp_pos _) hc
  have h₂ : 0 < (120002:ℝ)/c^2 := div_pos (by norm_num) (sq_pos_of_pos hc)
  have h₃ : 0 < (1:ℝ)/c := one_div_pos.mpr hc
  constructor
  · positivity
  constructor
  · linarith only [h₂,h₃]
  constructor <;> linarith only [h₁,h₂,h₃]

/-- The existing dyadic theorem supplies the Section 6 energy bound for
an actual binary law and its literal dyadic convolution scale. -/
theorem exists_source_dyadic_energy {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [FiniteDimensional (ZMod 2) V] [Fintype (Module.Dual (ZMod 2) V)]
    (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (c F z n b r : ℝ) (hc : 0 < c) (hc₁ : c ≤ 1) (hF : 1 ≤ F)
    (hz : 0 ≤ z) (hn : 0 ≤ n) (hb : 0 ≤ b) (hbn : b ≤ n+2) (hr : 1 ≤ r)
    (hdim : Real.log (Fintype.card V : ℝ) ≤ z*F)
    (hcoset : ∀ (H : Submodule (ZMod 2) V) (a : V),
      (∑ x : V, if x-a ∈ H then μ x else 0) ≤
        Real.exp (b-(c/F)*(Module.finrank (ZMod 2) V-Module.finrank (ZMod 2) H : ℕ))) :
    ∃ k : ℕ, (2:ℝ)^(2*k) ≤ r ∧ r < 4*(2:ℝ)^(2*k) ∧
      (Real.log ((Fintype.card V : ℝ)*∑ x : V, countingConvolutionPower μ (2^k) x^2)+Real.log r)/(c/F) ≤
        (Real.exp 1/c+120002/c^2+1/c)*
          (z*F^2*Real.exp (-(c/240000)*Real.log r/F)+(n+Real.log r+1)*F^2) := by
  have hFpos : 0 < F := zero_lt_one.trans_le hF
  have hlam : 0 < c/F := div_pos hc hFpos
  have hlam₁ : c/F ≤ 1 := (div_le_one hFpos).mpr (hc₁.trans hF)
  obtain ⟨k,hlo,hup,henergy⟩ := exists_sqrt_dyadic_energy_bound μ hμ hmass (c/F) b r
    hlam hlam₁ hb hr hcoset
  obtain ⟨hA,hAexp,hAconst,hAgap⟩ := source_energy_prefactor_bounds c hc
  refine ⟨k,hlo,hup,?_⟩
  apply source_dyadic_energy_scaling c F z n b (Real.log r) _ _ hc hF hz hn
    (Real.log_nonneg hr) hbn hA.le hAexp hAconst hAgap
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdim (Real.exp_pos 1).le)
    (Real.exp_pos (-(c/F)*Real.log r/240000)).le
  linarith only [henergy,hh]
end BinaryAdjacencyRank
