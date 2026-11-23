module

public import BinaryAdjacencyRank.RareEventMoments
public import Mathlib.Analysis.SpecificLimits.Basic

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Split a positive integer-valued exponential moment at q₀, then bound
the large values by shifted upper-tail probabilities. -/
theorem positive_exponential_moment_le_tails {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (d q₀ : ℕ)
    (hW : ∀ x, W x ≤ d) (t : ℝ) (ht : 0 ≤ t) :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      Real.exp (t * q₀) * (∑ x : Ω, if 0 < W x then μ x else 0) +
      ∑ j ∈ Finset.range (d + 1), Real.exp (t * (q₀ + 1 + j : ℕ)) *
        (∑ x : Ω, if q₀ + 1 + j ≤ W x then μ x else 0) := by
  have hpoint (x : Ω) :
      (if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
        Real.exp (t * q₀) * (if 0 < W x then μ x else 0) +
        ∑ j ∈ Finset.range (d + 1), Real.exp (t * (q₀ + 1 + j : ℕ)) *
          (if q₀ + 1 + j ≤ W x then μ x else 0) := by
    have hμx : 0 ≤ μ x := hμ x
    by_cases hw : 0 < W x
    · simp only [hw, ite_true]
      by_cases hsmall : W x ≤ q₀
      · have hh : μ x * Real.exp (t * W x) ≤ Real.exp (t * q₀) * μ x := by
          have hsmallR : (W x : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hsmall
          have hh' := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hsmallR ht)) (hμ x)
          simpa only [mul_comm] using hh'
        exact hh.trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by positivity)))
      · let j := W x - (q₀ + 1)
        have hindex : j ∈ Finset.range (d + 1) := by
          simp only [Finset.mem_range]
          have hh := hW x
          dsimp [j]
          omega
        have hvalue : q₀ + 1 + j = W x := by dsimp [j]; omega
        have hsingle := Finset.single_le_sum
          (f := fun j : ℕ => Real.exp (t * (q₀ + 1 + j : ℕ)) *
            (if q₀ + 1 + j ≤ W x then μ x else 0))
          (fun _ _ => by positivity) hindex
        rw [hvalue, ite_eq_left le_rfl] at hsingle
        have hsingle' : μ x * Real.exp (t * W x) ≤
            ∑ j ∈ Finset.range (d + 1), Real.exp (t * (q₀ + 1 + j : ℕ)) *
              (if q₀ + 1 + j ≤ W x then μ x else 0) := by
          simpa only [mul_comm] using hsingle
        exact hsingle'.trans (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (hμ x)))
    · simp only [hw, ite_false, mul_zero, zero_add]
      exact Finset.sum_nonneg (fun _ _ => by positivity)
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm] using hsum

/-- A geometric tail beyond q₀ controls the weighted exceptional dimension
moment. The two input probability estimates match the two candidate bounds
in Lemma 5; no independence of the dimension itself is assumed. -/
theorem exponential_moment_of_two_tail_bounds {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (d q₀ : ℕ)
    (hW : ∀ x, W x ≤ d) (t A β p : ℝ) (ht : 0 ≤ t) (hdecay : 1 ≤ β - t)
    (hpositive : (∑ x : Ω, if 0 < W x then μ x else 0) ≤ p)
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ x : Ω, if q ≤ W x then μ x else 0) ≤ Real.exp (A - β * q)) :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      Real.exp (t * q₀) * p + 2 * Real.exp (A - (β - t) * (q₀ + 1 : ℕ)) := by
  let u := β - t
  have hu : 1 ≤ u := hdecay
  have hratio : Real.exp (-u) ≤ (1 / 2 : ℝ) := by
    have hh : 2 ≤ Real.exp u := by linarith only [Real.add_one_le_exp u, hu]
    have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hh
    simpa only [Real.exp_neg, one_div] using hr
  have hgeom : (∑ j ∈ Finset.range (d + 1), Real.exp (-u) ^ j) ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (d + 1), (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum (fun j _ => pow_le_pow_left₀ (Real.exp_pos _).le hratio j)
      _ ≤ _ := sum_geometric_two_le _
  have htailSum :
      (∑ j ∈ Finset.range (d + 1), Real.exp (t * (q₀ + 1 + j : ℕ)) *
        (∑ x : Ω, if q₀ + 1 + j ≤ W x then μ x else 0)) ≤
      2 * Real.exp (A - u * (q₀ + 1 : ℕ)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (d + 1), Real.exp (t * (q₀ + 1 + j : ℕ)) *
          Real.exp (A - β * (q₀ + 1 + j : ℕ)) := by
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (htail _ (by omega)) (Real.exp_pos _).le
      _ = Real.exp (A - u * (q₀ + 1 : ℕ)) *
          (∑ j ∈ Finset.range (d + 1), Real.exp (-u) ^ j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1
        push_cast
        dsimp [u]
        ring
      _ ≤ Real.exp (A - u * (q₀ + 1 : ℕ)) * 2 :=
        mul_le_mul_of_nonneg_left hgeom (Real.exp_pos _).le
      _ = _ := by ring
  have hfirst := mul_le_mul_of_nonneg_left hpositive (Real.exp_pos (t * q₀)).le
  exact (positive_exponential_moment_le_tails μ W hμ d q₀ hW t ht).trans
    (add_le_add hfirst htailSum)

/-- Explicit absorption of the two dimension tails into an exponentially
small exceptional weighted moment. -/
theorem exceptional_exponential_moment_bound {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (d q₀ : ℕ)
    (hW : ∀ x, W x ≤ d) (t A β c z : ℝ) (ht : 0 ≤ t) (hdecay : 1 ≤ β - t)
    (hcz : 8 ≤ c * z) (hcost : t * q₀ ≤ c * z / 4)
    (hcut : A - (β - t) * (q₀ + 1 : ℕ) ≤ -c * z)
    (hpositive : (∑ x : Ω, if 0 < W x then μ x else 0) ≤ Real.exp (-c * z))
    (htail : ∀ q : ℕ, q₀ < q →
      (∑ x : Ω, if q ≤ W x then μ x else 0) ≤ Real.exp (A - β * q)) :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      Real.exp (-c * z / 2) := by
  have hmoment := exponential_moment_of_two_tail_bounds μ W hμ d q₀ hW t A β
    (Real.exp (-c * z)) ht hdecay hpositive htail
  have hfirst : Real.exp (t * q₀) * Real.exp (-c * z) ≤ Real.exp (-3 * c * z / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith only [hcost]
  have hsecond : Real.exp (A - (β - t) * (q₀ + 1 : ℕ)) ≤ Real.exp (-3 * c * z / 4) :=
    Real.exp_le_exp.mpr (by linarith only [hcut, hcz])
  have hthree : 3 ≤ Real.exp (c * z / 4) := by
    linarith only [Real.add_one_le_exp (c * z / 4), hcz]
  have hfinal : 3 * Real.exp (-3 * c * z / 4) ≤ Real.exp (-c * z / 2) := by
    calc
      _ ≤ Real.exp (c * z / 4) * Real.exp (-3 * c * z / 4) :=
        mul_le_mul_of_nonneg_right hthree (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (by linarith only [hmoment, hfirst, hsecond] :
    (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤
      3 * Real.exp (-3 * c * z / 4)).trans hfinal

/-- The exceptional weighted dimension moment controls the full inflation
factor appearing in the averaged candidate upper bound. -/
theorem exponential_moment_le_one_add_exceptional {Ω : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (W : Ω → ℕ) (hμ : ∀ x, 0 ≤ μ x) (hmass : ∑ x, μ x = 1)
    (t η : ℝ) (herror :
      (∑ x : Ω, if 0 < W x then μ x * Real.exp (t * W x) else 0) ≤ η) :
    (∑ x : Ω, μ x * Real.exp (t * W x)) ≤ 1 + η := by
  have hpoint : ∀ x : Ω, μ x * Real.exp (t * W x) ≤
      μ x + (if 0 < W x then μ x * Real.exp (t * W x) else 0) := by
    intro x
    by_cases hw : 0 < W x
    · simp only [hw, ite_true]
      exact le_add_of_nonneg_left (hμ x)
    · have hz : W x = 0 := by omega
      simp only [hz, Nat.cast_zero, mul_zero, Real.exp_zero, mul_one,
        lt_self_iff_false, ite_false, add_zero, le_refl]
  have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) => hpoint x)
  rw [Finset.sum_add_distrib, hmass] at hh
  exact hh.trans (add_le_add le_rfl herror)

end BinaryAdjacencyRank
