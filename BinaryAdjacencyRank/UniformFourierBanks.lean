module

public import BinaryAdjacencyRank.FourierBanks
public import BinaryAdjacencyRank.FourierBankBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank

/-- Fixed polynomial bounds are eventually below any positive exponential. -/
theorem eventually_power_le_exp (a : ℕ) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ z : ℝ in atTop, z ^ a ≤ Real.exp (b * z) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a : ℝ) b hb
  have hevent : ∀ᶠ z : ℝ in atTop, z ^ a * Real.exp (-b * z) < 1 := by
    simpa only [Real.rpow_natCast] using ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hevent] with z hz
  have he : Real.exp (-b * z) * Real.exp (b * z) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  have hm := mul_lt_mul_of_pos_right hz (Real.exp_pos (b * z))
  have hlt : z ^ a < Real.exp (b * z) := by
    simpa only [mul_assoc, he, mul_one, one_mul] using hm
  exact hlt.le

/-- One eventual threshold makes the bank union budget valid for every
polynomial number of banks, physical reservoir and dimension in the cubic
rank regime. Its quantifiers are uniform in all varying parameters. -/
theorem eventually_uniform_fourier_bank_budget (a : ℕ) :
    ∀ᶠ z : ℝ in atTop, ∀ (F P N : ℝ) (d : ℕ), 1 ≤ F → F ^ 3 ≤ Real.log z →
      0 < P → P ≤ z ^ a → (d : ℝ) ≤ z * F → Real.exp ((9 / 10 : ℝ) * z) ≤ N →
      2 * P * ((2 : ℝ) ^ d + 1) *
        Real.exp (- ((Real.exp (-z / 10) / 4) * N / P) ^ 2 / (2 * N)) < 1 := by
  filter_upwards [eventually_power_le_exp a (1 / 20) (by norm_num),
    eventually_power_le_exp 2 (1 / 20) (by norm_num), eventually_ge_atTop (1000 : ℝ)]
    with z hpoly hsq hz
  intro F P N d hF hcubic hP₀ hP hd hN
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hFcube : F ≤ F ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hF (show 1 ≤ 3 by decide)
  have hFz : F ≤ z := (hFcube.trans hcubic).trans
    ((Real.log_le_sub_one_of_pos hzpos).trans (by linarith))
  have hdim : (d : ℝ) ≤ z ^ 2 := by
    have hh := mul_le_mul_of_nonneg_left hFz hzpos.le
    nlinarith only [hd, hh]
  exact fourier_bank_budget_of_exponential_bounds N P z d hz hN hP₀
    (by simpa only [one_div_mul_eq_div] using hP.trans hpoly)
    (by simpa only [one_div_mul_eq_div] using hdim.trans hsq)

/-- Uniform Fourier-bank existence. The logarithmic order threshold is chosen
before the physical types, label space, number of banks and rank factor.
The bank Fourier error is exp(-z/10), with bank sizes within exp(-z/10)/4
of their uniform target. -/
theorem exists_uniform_fourier_banks (a : ℕ) :
    ∃ z₀ : ℝ, 0 < z₀ ∧ ∀ (z F : ℝ), z₀ ≤ z → 1 ≤ F → F ^ 3 ≤ Real.log z →
      ∀ {V E C : Type*} [Fintype V] [Fintype C] [Nonempty C]
        [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E],
      ∀ (f : V → E) (X : Finset V), X.Nonempty →
        Real.exp ((9 / 10 : ℝ) * z) ≤ (X.card : ℝ) →
        (Fintype.card C : ℝ) ≤ z ^ a → (Module.finrank (ZMod 2) E : ℝ) ≤ z * F →
        ∃ B : C → Finset V,
          (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
          (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
          (∀ i, (B i).Nonempty ∧
            |((B i).card : ℝ) - X.card / Fintype.card C| ≤
              (Real.exp (-z / 10) / 4) * X.card / Fintype.card C ∧
            (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
            ∀ L : Module.Dual (ZMod 2) E,
              |binaryFourier f (B i) L - binaryFourier f X L| ≤ Real.exp (-z / 10)) := by
  obtain ⟨Z, hZ⟩ := eventually_atTop.mp (eventually_uniform_fourier_bank_budget a)
  refine ⟨max 1000 Z, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000) (le_max_left _ _), ?_⟩
  intro z F hz hF hcubic V E C instV instC instNE instAdd instMod instDim f X hX hN hP hd
  have hzpos : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1000)
    ((le_max_left _ _).trans hz)
  have hCpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hbudget := hZ z ((le_max_right 1000 Z).trans hz) F (Fintype.card C) X.card
    (Module.finrank (ZMod 2) E) hF hcubic hCpos hP hd hN
  have heps : Real.exp (-z / 10) / 4 ≤ 1 / 2 := by
    have hh : Real.exp (-z / 10) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith only [hzpos])
    linarith only [hh]
  obtain ⟨B, hsub, hdisj, hcover, hbank⟩ := exists_fourier_banks (C := C) f X hX
    (Real.exp (-z / 10) / 4) (by positivity) heps hbudget
  refine ⟨B, hsub, hdisj, hcover, ?_⟩
  intro i
  obtain ⟨hB, hsize, hlarge, hFourier⟩ := hbank i
  refine ⟨hB, hsize, hlarge, ?_⟩
  intro L
  have heq : 4 * (Real.exp (-z / 10) / 4) = Real.exp (-z / 10) := by ring
  simpa only [heq] using hFourier L

end BinaryAdjacencyRank
