module

public import BinaryAdjacencyRank.RandomBanks
public import BinaryAdjacencyRank.BankFourierTransfer
public import Mathlib.FieldTheory.Finiteness

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A fully finite Fourier-bank construction. Independent assignment gives
nearly equal disjoint physical banks and simultaneous Fourier approximation,
provided the explicit Hoeffding union budget is below one. The constant test
is included among the 2^d+1 tests to control every bank's denominator. -/
theorem exists_fourier_banks {V E C : Type*} [Fintype V] [Fintype C] [Nonempty C]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (ε : ℝ) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (hbudget : 2 * (Fintype.card C : ℝ) * ((2 : ℝ) ^ Module.finrank (ZMod 2) E + 1) *
      Real.exp (- (ε * X.card / Fintype.card C) ^ 2 / (2 * X.card)) < 1) :
    ∃ B : C → Finset V,
      (∀ i, B i ⊆ X) ∧ (Pairwise fun i j => Disjoint (B i) (B j)) ∧
      (∀ v ∈ X, ∃! i : C, v ∈ B i) ∧
      (∀ i, (B i).Nonempty ∧
        |((B i).card : ℝ) - X.card / Fintype.card C| ≤ ε * X.card / Fintype.card C ∧
        (X.card : ℝ) ≤ 2 * Fintype.card C * (B i).card ∧
        ∀ L : Module.Dual (ZMod 2) E, |binaryFourier f (B i) L - binaryFourier f X L| ≤ 4 * ε) := by
  let : Finite (Module.Dual (ZMod 2) E) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) E) := Fintype.ofFinite _
  let F : Option (Module.Dual (ZMod 2) E) → V → ℝ := fun k v =>
    match k with
    | none => 1
    | some L => binarySign (L (f v))
  have hF (k : Option (Module.Dual (ZMod 2) E)) (v : V) (_ : v ∈ X) : |F k v| ≤ 1 := by
    cases k with
    | none => norm_num [F]
    | some L => exact (binarySign_abs (L (f v))).le
  have hcard : Fintype.card (Module.Dual (ZMod 2) E) = 2 ^ Module.finrank (ZMod 2) E := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, Subspace.dual_finrank_eq]
  have hτ : 0 ≤ ε * (X.card : ℝ) / Fintype.card C := by positivity
  obtain ⟨a, ha⟩ := exists_balanced_bank_assignment (C := C) X F hF
    (ε * X.card / Fintype.card C) hτ (by
      simpa only [Fintype.card_option, hcard, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
        Nat.cast_ofNat] using hbudget)
  let B := fun i : C => X.filter (fun v => a v = i)
  have hP : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hsize (i : C) : |((B i).card : ℝ) - X.card / Fintype.card C| ≤
      ε * X.card / Fintype.card C := by
    have hh := (ha i none).le
    simpa [B, F] using hh
  have hsum (i : C) (L : Module.Dual (ZMod 2) E) :
      |(∑ v ∈ B i, binarySign (L (f v))) -
        (∑ v ∈ X, binarySign (L (f v))) / Fintype.card C| ≤ ε * X.card / Fintype.card C := by
    have hh := (ha i (some L)).le
    simpa only [B, F, Finset.sum_filter] using hh
  refine ⟨B, fun i => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2)
  · intro v hv
    refine ⟨a v, Finset.mem_filter.mpr ⟨hv, rfl⟩, ?_⟩
    intro i hi
    exact (Finset.mem_filter.mp hi).2.symm
  · intro i
    obtain ⟨hB, hFourier⟩ := bank_fourier_error_of_raw_sums f X (B i) hX (Fintype.card C : ℝ)
      ε hP hε₀ (by linarith) (hsize i) (hsum i)
    refine ⟨hB, hsize i, ?_, ?_⟩
    · have hlow := (abs_le.mp (hsize i)).1
      rw [mul_div_assoc] at hlow
      have hquot : (X.card : ℝ) / Fintype.card C ≤ 2 * (B i).card := by
        have hn : (0 : ℝ) ≤ (X.card : ℝ) / Fintype.card C := by positivity
        nlinarith only [hlow, mul_nonneg (show 0 ≤ 1 / 2 - ε by linarith) hn]
      have hh := (div_le_iff₀ hP).mp hquot
      nlinarith only [hh]
    · intro L
      apply (hFourier L).trans
      apply (div_le_iff₀ (show 0 < 1 - ε by linarith)).mpr
      nlinarith only [mul_nonneg hε₀ (show 0 ≤ 1 - 2 * ε by linarith)]

end BinaryAdjacencyRank
