module

public import BinaryAdjacencyRank.BSGBridge
public import Mathlib.Data.NNRat.BigOperators

public section
open scoped Classical Pointwise BigOperators Combinatorics.Additive'
namespace BinaryAdjacencyRank

/-- The normalized upstream energy is the raw representation-count squared
sum divided by the cube of the ambient cardinality. -/
theorem normalized_energy_eq_counting_energy {E : Type*} [AddCommGroup E] [Fintype E]
    (A : Finset E) :
    (A.addEnergy' A : ℝ) =
      (∑ x : E, (((A ×ˢ A).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2) /
        (Fintype.card E : ℝ) ^ 3 := by
  rw [Finset.addEnergy'_eq_sum_sq]
  push_cast
  rfl

/-- The upstream set BSG theorem with a raw counting-energy hypothesis.
All normalization and cardinality conversions are explicit. -/
theorem bsg_subset_of_counting_energy {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype E] (A : Finset E) (hA : A.Nonempty) (Q : ℝ) (hQ : 0 < Q)
    (henergy : (A.card : ℝ) ^ 3 ≤
      Q * ∑ x : E, (((A ×ˢ A).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2) :
    ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) / (16 * Q) ≤ (B.card : ℝ) ∧
      ((B + B).card : ℝ) ≤ 2 ^ (14 : ℕ) * Q ^ 6 * B.card := by
  have hN : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hraw : Q⁻¹ * (A.card : ℝ) ^ 3 ≤
      ∑ x : E, (((A ×ˢ A).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2 := by
    have hh : (A.card : ℝ) ^ 3 / Q ≤
        ∑ x : E, (((A ×ˢ A).filter (fun yz => yz.1 + yz.2 = x)).card : ℝ) ^ 2 :=
      (div_le_iff₀ hQ).mpr (by simpa only [mul_comm] using henergy)
    simpa only [div_eq_mul_inv, mul_comm] using hh
  have hnorm : Q⁻¹ * (A.dens : ℝ) ^ 3 ≤ (A.addEnergy' A : ℝ) := by
    rw [normalized_energy_eq_counting_energy, Finset.nnratCast_dens, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos hN 3)).mpr hraw
  obtain ⟨B, hsub, hlarge, hdouble⟩ := BSG_self' hQ.le hA hnorm
  have hlarge' : (A.card : ℝ) / (16 * Q) ≤ B.card := by
    simp only [Finset.nnratCast_dens] at hlarge
    have hh := (mul_le_mul_iff_left₀ hN).mpr hlarge
    field_simp at hh ⊢
    nlinarith
  have hdouble' : ((B - B).card : ℝ) ≤ 2 ^ (14 : ℕ) * Q ^ (6 : ℕ) * B.card := by
    simp only [Finset.nnratCast_dens] at hdouble
    have hh := (mul_le_mul_iff_left₀ hN).mpr hdouble
    field_simp at hh
    nlinarith
  have hsame : B - B = B + B := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_add, ZModModule.sub_eq_add]
  have hpos : (0 : ℝ) < B.card :=
    (div_pos (by exact_mod_cast hA.card_pos) (mul_pos (by norm_num) hQ)).trans_le hlarge'
  refine ⟨B, hsub, Finset.card_pos.mp (by exact_mod_cast hpos), hlarge', ?_⟩
  simpa only [hsame] using hdouble'

end BinaryAdjacencyRank
