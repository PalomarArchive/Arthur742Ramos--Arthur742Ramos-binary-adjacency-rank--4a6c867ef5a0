module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every coefficient of a nonempty physical-vertex law lies in [-1,1]. -/
theorem binaryFourier_abs_le_one {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty) (L : Module.Dual (ZMod 2) E) :
    |binaryFourier f X L| ≤ 1 := by
  have hN : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  change |(∑ v ∈ X, binarySign (L (f v))) / X.card| ≤ 1
  rw [abs_div, abs_of_pos hN]
  apply (div_le_one hN).mpr
  calc
    _ ≤ ∑ v ∈ X, |binarySign (L (f v))| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp [binarySign_abs]

/-- Raw sum and size errors imply a normalized-average error, with the
small denominator controlled explicitly. -/
theorem normalized_average_error (M m a b ε : ℝ) (hM : 0 < M)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hb : |b| ≤ 1)
    (hsize : |m - M| ≤ ε * M) (hsum : |a - M * b| ≤ ε * M) :
    0 < m ∧ |a / m - b| ≤ 2 * ε / (1 - ε) := by
  have hlow : (1 - ε) * M ≤ m := by
    have := (abs_le.mp hsize).1
    linarith
  have hlowpos : 0 < (1 - ε) * M := mul_pos (by linarith) hM
  have hm : 0 < m := hlowpos.trans_le hlow
  have hdiff : |M - m| ≤ ε * M := by simpa only [abs_sub_comm] using hsize
  have hnum : |a - m * b| ≤ 2 * ε * M := by
    calc
      _ = |(a - M * b) + (M - m) * b| := by congr 1; ring
      _ ≤ |a - M * b| + |(M - m) * b| := abs_add_le _ _
      _ ≤ ε * M + ε * M * 1 := by
        rw [abs_mul]
        exact add_le_add hsum (mul_le_mul hdiff hb (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hform : a / m - b = (a - m * b) / m := by field_simp
  refine ⟨hm, ?_⟩
  rw [hform, abs_div, abs_of_pos hm]
  calc
    _ ≤ (2 * ε * M) / m := div_le_div_of_nonneg_right hnum hm.le
    _ ≤ (2 * ε * M) / ((1 - ε) * M) :=
      div_le_div_of_nonneg_left (by positivity) hlowpos hlow
    _ = _ := by field_simp

/-- Simultaneous raw character-sum concentration and bank-size concentration
produce the normalized Fourier approximation needed by Lemma 3. -/
theorem bank_fourier_error_of_raw_sums {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X B : Finset V) (hX : X.Nonempty) (P ε : ℝ) (hP : 0 < P)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1)
    (hsize : |(B.card : ℝ) - X.card / P| ≤ ε * (X.card : ℝ) / P)
    (hsum : ∀ L : Module.Dual (ZMod 2) E,
      |(∑ v ∈ B, binarySign (L (f v))) - (∑ v ∈ X, binarySign (L (f v))) / P| ≤
        ε * (X.card : ℝ) / P) :
    B.Nonempty ∧ ∀ L : Module.Dual (ZMod 2) E,
      |binaryFourier f B L - binaryFourier f X L| ≤ 2 * ε / (1 - ε) := by
  have hN : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hM : (0 : ℝ) < (X.card : ℝ) / P := div_pos hN hP
  have hform (L : Module.Dual (ZMod 2) E) :
      ((X.card : ℝ) / P) * binaryFourier f X L = (∑ v ∈ X, binarySign (L (f v))) / P := by
    change ((X.card : ℝ) / P) * ((∑ v ∈ X, binarySign (L (f v))) / X.card) = _
    field_simp
  have hbound (L : Module.Dual (ZMod 2) E) := normalized_average_error
    ((X.card : ℝ) / P) B.card (∑ v ∈ B, binarySign (L (f v))) (binaryFourier f X L) ε
    hM hε₀ hε₁ (binaryFourier_abs_le_one f X hX L)
    (by simpa only [mul_div_assoc] using hsize)
    (by rw [hform]; simpa only [mul_div_assoc] using hsum L)
  have hB : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast (hbound 0).1)
  exact ⟨hB, fun L => (hbound L).2⟩

/-- Passing to a sufficiently large physical bank multiplies any original
restriction-mass bound by at most the reciprocal size fraction. -/
theorem bank_restriction_fraction_le {V : Type*} (X B : Finset V) (hX : X.Nonempty)
    (hBX : B ⊆ X) (P M : ℝ) (hM : 0 ≤ M) (hsize : (X.card : ℝ) ≤ P * B.card)
    (p : V → Prop) [DecidablePred p] (hmass : ((X.filter p).card : ℝ) / X.card ≤ M) :
    ((B.filter p).card : ℝ) / B.card ≤ P * M := by
  have hN : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hB : B.Nonempty := by
    by_contra h
    have hz := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hz] at hsize
    norm_num at hsize
    exact hX.ne_empty hsize
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsub : (B.filter p).card ≤ (X.filter p).card :=
    Finset.card_le_card (Finset.filter_subset_filter p hBX)
  have hsubR : ((B.filter p).card : ℝ) ≤ (X.filter p).card := by exact_mod_cast hsub
  have hg := (div_le_iff₀ hN).mp hmass
  have hmul := mul_le_mul_of_nonneg_left hsize hM
  apply (div_le_iff₀ hBpos).mpr
  nlinarith only [hsubR, hg, hmul]

/-- Uniform bank Fourier approximation transfers both the nontrivial gap
and the small-spectrum complement estimate with one additive error. -/
theorem bank_fourier_bounds_transfer {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X B : Finset V) (S : Finset (Module.Dual (ZMod 2) E)) (γ η ε : ℝ)
    (happrox : ∀ L : Module.Dual (ZMod 2) E, |binaryFourier f B L - binaryFourier f X L| ≤ ε)
    (hgap : ∀ L ≠ 0, |binaryFourier f X L| ≤ γ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ η) :
    (∀ L ≠ 0, |binaryFourier f B L| ≤ γ + ε) ∧
      (∀ L ∉ S, |binaryFourier f B L| ≤ η + ε) := by
  have hbound (L : Module.Dual (ZMod 2) E) (c : ℝ) (hc : |binaryFourier f X L| ≤ c) :
      |binaryFourier f B L| ≤ c + ε := by
    calc
      _ = |(binaryFourier f B L - binaryFourier f X L) + binaryFourier f X L| := by
        congr 1
        ring
      _ ≤ |binaryFourier f B L - binaryFourier f X L| + |binaryFourier f X L| := abs_add_le _ _
      _ ≤ _ := by linarith only [happrox L, hc]
  exact ⟨fun L hL => hbound L γ (hgap L hL), fun L hL => hbound L η (hsmall L hL)⟩

end BinaryAdjacencyRank
