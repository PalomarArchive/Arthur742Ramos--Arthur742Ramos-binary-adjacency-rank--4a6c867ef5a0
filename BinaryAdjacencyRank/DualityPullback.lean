module

public import BinaryAdjacencyRank.SpectralDuality
public import BinaryAdjacencyRank.DyadicBins

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A binary rectangle on a set of sums pulls back through one sumset step.
Choosing a vertex of maximum degree suffices: all its neighbors have the same
trace after restricting the columns to one binary level class. -/
theorem duality_pullback_of_sum_pairs {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S : Finset E) (Y : Finset F) (hY : Y.Nonempty)
    (c : ZMod 2) (hrect : ∀ s ∈ S, ∀ y ∈ Y, B s y = c)
    (hpairs : ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).Nonempty) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤ A.card * A'.card ∧
      Y.card ≤ 2 * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  let P := (A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)
  obtain ⟨xy, hxy⟩ := hpairs
  have hA : A.Nonempty := ⟨xy.1, (Finset.mem_product.mp (Finset.mem_filter.mp hxy).1).1⟩
  let d := fun x => (A.filter (fun z => x + z ∈ S)).card
  obtain ⟨x₀, hx₀, hmax⟩ := A.exists_max_image d hA
  let A' := A.filter (fun z => x₀ + z ∈ S)
  have hcount : P.card = ∑ x ∈ A, d x := by
    calc
      _ = ∑ xy ∈ A ×ˢ A, if xy.1 + xy.2 ∈ S then (1 : ℕ) else 0 := by
        simp only [P, Finset.sum_boole, Nat.cast_id]
      _ = ∑ x ∈ A, ∑ z ∈ A, if x + z ∈ S then (1 : ℕ) else 0 :=
        Finset.sum_product' A A (fun x z => if x + z ∈ S then (1 : ℕ) else 0)
      _ = _ := by simp only [Finset.sum_boole, Nat.cast_id, d]
  have hsize : P.card ≤ A.card * A'.card := by
    calc
      _ = ∑ x ∈ A, d x := hcount
      _ ≤ ∑ _ ∈ A, d x₀ := Finset.sum_le_sum hmax
      _ = _ := by simp [A', d]
  have hA' : A'.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨xy, hxy⟩
    nlinarith
  obtain ⟨Y', hsubY, hhalf, b, hb⟩ := exists_large_binary_class Y (fun y => B x₀ y)
  have hY' : Y'.Nonempty := by
    apply Finset.card_pos.mp
    have := hY.card_pos
    omega
  refine ⟨A', Y', Finset.filter_subset _ _, hsubY, hA', hY', hsize, hhalf, c - b, ?_⟩
  intro x hx y hy
  have hs := hrect (x₀ + x) (Finset.mem_filter.mp hx).2 y (hsubY hy)
  have ht := hb y hy
  have hadd : B (x₀ + x) y = B x₀ y + B x y := by simp
  rw [hadd, ht] at hs
  exact eq_sub_of_add_eq' hs

/-- Quantitative pullback from a rectangle in a dyadic representation bin.
The row loss is at most a factor two relative to the fraction of retained
sums; the column loss is at most one half. No connected-component argument
or choice of graph loop convention is required. -/
theorem duality_pullback_from_dyadic_bin {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S T : Finset E) (Y : Finset F) (hTS : T ⊆ S)
    (hT : T.Nonempty) (hY : Y.Nonempty) (j : ℕ)
    (hrep : ∀ s ∈ S, 2 ^ j ≤ sumRepresentationCount A s ∧
      sumRepresentationCount A s < 2 ^ (j + 1))
    (α : ℝ) (hα : 0 ≤ α) (hsize : α * S.card ≤ (T.card : ℝ))
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      α * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤
        2 * (A.card : ℝ) * A'.card ∧
      Y.card ≤ 2 * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  have hP : ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).Nonempty := by
    obtain ⟨s, hs⟩ := hT
    have hpos : 0 < sumRepresentationCount A s :=
      (Nat.pow_pos (by decide)).trans_le (hrep s (hTS hs)).1
    obtain ⟨xy, hxy⟩ := Finset.card_pos.mp hpos
    refine ⟨xy, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxy).1, ?_⟩⟩
    simpa only [(Finset.mem_filter.mp hxy).2] using hs
  have hlower := sum_pairs_card_lower_of_representations A T (2 ^ j)
    (fun s hs => (hrep s (hTS hs)).1)
  have hupper : ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card ≤
      2 ^ (j + 1) * S.card := by
    rw [← sum_sumRepresentationCount]
    calc
      _ ≤ ∑ _ ∈ S, 2 ^ (j + 1) := Finset.sum_le_sum (fun s hs => (hrep s hs).2.le)
      _ = _ := by simp [mul_comm]
  obtain ⟨A', Y', hAA, hYY, hA', hY', hpair, hhalf, c', hc'⟩ :=
    duality_pullback_of_sum_pairs B A T Y hY c hrect hP
  refine ⟨A', Y', hAA, hYY, hA', hY', ?_, hhalf, c', hc'⟩
  have hup : (((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card : ℝ) ≤
      2 * (2 : ℝ) ^ j * S.card := by
    have hh : (((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card : ℝ) ≤
        (2 : ℝ) ^ (j + 1) * S.card := by exact_mod_cast hupper
    nlinarith [pow_succ (2 : ℝ) j]
  have hlo : (2 : ℝ) ^ j * T.card ≤
      (((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card : ℝ) := by exact_mod_cast hlower
  have hp : (((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ T)).card : ℝ) ≤
      (A.card : ℝ) * A'.card := by exact_mod_cast hpair
  have hmul₁ := mul_le_mul_of_nonneg_left hup hα
  have hmul₂ := mul_le_mul_of_nonneg_left hsize (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j)
  nlinarith

/-- A dense dyadic step pulls a rectangle back with an explicit relative row
loss. The density is measured on ordered pairs of physical rows. -/
theorem duality_pullback_of_dense_dyadic_bin {E F : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    (B : E →ₗ[ZMod 2] F →ₗ[ZMod 2] ZMod 2)
    (A S T : Finset E) (Y : Finset F) (hA : A.Nonempty) (hTS : T ⊆ S)
    (hT : T.Nonempty) (hY : Y.Nonempty) (j : ℕ)
    (hrep : ∀ s ∈ S, 2 ^ j ≤ sumRepresentationCount A s ∧
      sumRepresentationCount A s < 2 ^ (j + 1))
    (α θ : ℝ) (hα : 0 ≤ α) (hsize : α * S.card ≤ (T.card : ℝ))
    (hdense : θ * (A.card : ℝ) ^ 2 ≤
      ((A ×ˢ A).filter (fun p => p.1 + p.2 ∈ S)).card)
    (c : ZMod 2) (hrect : ∀ s ∈ T, ∀ y ∈ Y, B s y = c) :
    ∃ (A' : Finset E) (Y' : Finset F), A' ⊆ A ∧ Y' ⊆ Y ∧
      A'.Nonempty ∧ Y'.Nonempty ∧
      (α * θ / 2) * A.card ≤ (A'.card : ℝ) ∧
      Y.card ≤ 2 * Y'.card ∧
      ∃ c' : ZMod 2, ∀ x ∈ A', ∀ y ∈ Y', B x y = c' := by
  obtain ⟨A', Y', hAA, hYY, hA', hY', hrow, hcol, c', hc'⟩ :=
    duality_pullback_from_dyadic_bin B A S T Y hTS hT hY j hrep α hα hsize c hrect
  refine ⟨A', Y', hAA, hYY, hA', hY', ?_, hcol, c', hc'⟩
  have hApos : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hcombined := (mul_le_mul_of_nonneg_left hdense hα).trans hrow
  have hscaled : (A.card : ℝ) * ((α * θ / 2) * A.card) ≤
      (A.card : ℝ) * A'.card := by nlinarith [hcombined]
  exact (mul_le_mul_iff_right₀ hApos).mp hscaled

end BinaryAdjacencyRank
