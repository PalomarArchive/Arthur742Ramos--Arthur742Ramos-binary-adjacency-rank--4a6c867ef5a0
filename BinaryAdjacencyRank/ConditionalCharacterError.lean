module
public import BinaryAdjacencyRank.TwoCharacterCosetMass
public import BinaryAdjacencyRank.FourierAtomBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
/-- Equal distinguished character terms can have any real value. -/
theorem finite_two_equal_main_terms_error {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → ℝ) (a b : Λ) (hab : a ≠ b) (t : ℝ) (ha : F a = t) (hb : F b = t)
    (δ : ℝ) (hrest : ∀ x, x ≠ a → x ≠ b → |F x| ≤ δ) :
    |(∑ x : Λ, F x) - 2*t| ≤ ((Fintype.card Λ - 2 : ℕ) : ℝ) * δ := by
  classical
  let S := ((Finset.univ : Finset Λ).erase a).erase b
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset Λ) F (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add ((Finset.univ : Finset Λ).erase a) F
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have he : (∑ x : Λ, F x) - 2*t = ∑ x ∈ S, F x := by dsimp only [S]; linarith only [h₁,h₂,ha,hb]
  have hc : S.card = Fintype.card Λ - 2 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  rw [he]
  calc
    _ ≤ ∑ x ∈ S, |F x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, δ := by
      apply Finset.sum_le_sum
      intro x hx
      exact hrest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]

/-- Relative normalization preserves an additive character estimate when
both numerator and denominator are close to their two main terms. -/
theorem two_main_term_ratio_error (s Z N v ε : ℝ) (hs : 0 < s)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hv : |v| ≤ 1)
    (hZ : |s*Z-2| ≤ ε) (hN : |s*N-2*v| ≤ ε) :
    0 < Z ∧ |N/Z-v| ≤ 2*ε := by
  have hden : 1 ≤ s*Z := by have hh := (abs_le.mp hZ).1; linarith only [hh,hε₁]
  have hZpos : 0 < Z := by
    by_contra h
    have hh := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h)
    linarith only [hh,hden]
  have hprod : |v*(2-s*Z)| ≤ ε := by
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul hv hZ (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have he : s*(N-v*Z) = (s*N-2*v)+v*(2-s*Z) := by ring
  have hnum : s*|N-v*Z| ≤ 2*ε := by
    rw [← abs_of_pos hs,← abs_mul,he]
    exact (abs_add_le _ _).trans (by linarith only [hN,hprod])
  have hscaled : s*|N-v*Z| ≤ s*(2*ε*Z) := by
    have hh := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 2*ε)
    nlinarith only [hnum,hh]
  have hpre := (mul_le_mul_iff_right₀ hs).mp hscaled
  refine ⟨hZpos,?_⟩
  have hid : N/Z-v = (N-v*Z)/Z := by field_simp
  rw [hid,abs_div,abs_of_pos hZpos]
  exact (div_le_iff₀ hZpos).mpr hpre
/-- A paired parity expansion controls the change of any character mean
under actual affine-coset conditioning. -/
theorem affine_coset_character_mean_error {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (θ : Module.Dual (ZMod 2) V)
    (hpair : binarySign (η.val u) * (∑ x, μ x * binarySign ((θ+η.val) x)) =
      (∑ x, μ x * binarySign (θ x)))
    (δ : ℝ) (hδ : 0 ≤ δ) (hbudget : (Fintype.card C : ℝ) * δ ≤ 1)
    (hbase : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ)
    (hshift : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign ((θ+L.val) x)| ≤ δ) :
    0 < (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) /
      (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) -
        (∑ x, μ x * binarySign (θ x))| ≤ 2 * (Fintype.card C : ℝ) * δ := by
  classical
  let F : C → ℝ := fun L => binarySign (L.val u) * (∑ x, μ x * binarySign ((θ+L.val) x))
  let v : ℝ := ∑ x, μ x * binarySign (θ x)
  have hzero : F 0 = v := by simp only [F,Submodule.coe_zero,LinearMap.zero_apply,
    show binarySign (0 : ZMod 2) = 1 from rfl,add_zero,one_mul,v]
  have hn := finite_two_equal_main_terms_error F 0 η (Ne.symm hη) v hzero hpair δ (by
    intro L hL hLη
    simpa only [F,abs_mul,binarySign_abs,one_mul] using hshift L hL hLη)
  have he := affine_dual_coset_character_expansion C μ u θ
  change (Fintype.card C : ℝ) *
    (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) = ∑ L : C, F L at he
  rw [← he] at hn
  have hz := affine_coset_mass_two_character_error C μ hmass u η hη hparity δ hbase
  have hcost : ((Fintype.card C - 2 : ℕ) : ℝ) * δ ≤ (Fintype.card C : ℝ) * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card C) 2) hδ
  have hs : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hh := two_main_term_ratio_error (Fintype.card C)
    (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0)
    (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) v
    ((Fintype.card C : ℝ)*δ) hs (by positivity) hbudget
    (probability_fourier_abs_le_one μ hμ hmass θ) (hz.trans hcost) (hn.trans hcost)
  simpa only [mul_assoc] using hh
end BinaryAdjacencyRank
