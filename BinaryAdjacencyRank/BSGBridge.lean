module

public import BinaryAdjacencyRank.PFRBridge
public import AddCombi.BSG

public section
open scoped Classical Pointwise BigOperators Combinatorics.Additive'
namespace BinaryAdjacencyRank

/-! # Pair concentration to the set BSG theorem
These are explicit finite versions of the BSG input to §2.1. They do not
assert the weighted flattening alternative used in §2.2.
-/

/-- Cauchy–Schwarz converts pair concentration into a normalized energy bound. -/
theorem energy_bound_of_pair_concentration {E : Type*} [AddCommGroup E] [Fintype E]
    (A S : Finset E) (hA : A.Nonempty) (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * (A ×ˢ A |>.filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card) :
    (K ^ 2 * C)⁻¹ * (A.dens : ℝ) ^ 3 ≤ (A.addEnergy' A : ℝ) := by
  let P := (A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have ha : (0 : ℝ) < A.dens := by
    rw [Finset.nnratCast_dens]
    exact div_pos (by exact_mod_cast hA.card_pos) hn
  have he : (0 : ℝ) ≤ A.addEnergy' A := by positivity
  have hcs : (P.dens : ℝ) ^ 2 ≤ (S.dens : ℝ) * (A.addEnergy' A : ℝ) := by
    exact_mod_cast Finset.card_sq_le_card_mul_addEnergy' A A S
  have hp : (A.dens : ℝ) ^ 2 ≤ K * (P.dens : ℝ) := by
    simp only [Finset.nnratCast_dens, Fintype.card_prod, Nat.cast_mul]
    dsimp [P]
    rw [div_pow, ← mul_div_assoc, ← sq]
    exact (div_le_div_iff_of_pos_right (sq_pos_of_pos hn)).mpr hpairs
  have hs : (S.dens : ℝ) ≤ C * (A.dens : ℝ) := by
    simp only [Finset.nnratCast_dens]
    rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hn).mpr hsmall
  have hsq : (A.dens : ℝ) ^ 4 ≤ K ^ 2 * (P.dens : ℝ) ^ 2 := by
    have hh := pow_le_pow_left₀ (sq_nonneg (A.dens : ℝ)) hp 2
    nlinarith
  have hh : (A.dens : ℝ) * (A.dens : ℝ) ^ 3 ≤
      (A.dens : ℝ) * ((K ^ 2 * C) * (A.addEnergy' A : ℝ)) := by
    calc
      _ = (A.dens : ℝ) ^ 4 := by ring
      _ ≤ K ^ 2 * (P.dens : ℝ) ^ 2 := hsq
      _ ≤ K ^ 2 * ((S.dens : ℝ) * (A.addEnergy' A : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg K)
      _ ≤ K ^ 2 * ((C * (A.dens : ℝ)) * (A.addEnergy' A : ℝ)) := by gcongr
      _ = _ := by ring
  have henergy := (mul_le_mul_iff_right₀ ha).mp hh
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (mul_pos (sq_pos_of_pos hK) hC)).mpr (by nlinarith)

/-- The set BSG theorem in the cardinality form used by the approximate-duality
stopping argument. Constants are explicit; no weighted BSG assertion is used. -/
theorem bsg_subset_of_pair_concentration {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E]
    (A S : Finset E) (hA : A.Nonempty) (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card) :
    ∃ A' : Finset E, A' ⊆ A ∧ A'.Nonempty ∧
      (A.card : ℝ) / (16 * (K ^ 2 * C)) ≤ (A'.card : ℝ) ∧
      ((A' + A').card : ℝ) ≤ 2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ) * A'.card := by
  have he := energy_bound_of_pair_concentration A S hA K C hK hC hpairs hsmall
  have hQ : 0 < K ^ 2 * C := mul_pos (sq_pos_of_pos hK) hC
  obtain ⟨A', hsub, hlarge, hdouble⟩ := BSG_self' hQ.le hA he
  have hn : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hlarge' : (A.card : ℝ) / (16 * (K ^ 2 * C)) ≤ A'.card := by
    simp only [Finset.nnratCast_dens] at hlarge
    have hh := (mul_le_mul_iff_left₀ hn).mpr hlarge
    field_simp at hh ⊢
    nlinarith
  have hdouble' : ((A' - A').card : ℝ) ≤ 2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ) * A'.card := by
    simp only [Finset.nnratCast_dens] at hdouble
    have hh := (mul_le_mul_iff_left₀ hn).mpr hdouble
    field_simp at hh
    nlinarith
  have hsame : A' - A' = A' + A' := by
    ext x
    simp only [Finset.mem_sub, Finset.mem_add]
    simp only [ZModModule.sub_eq_add]
  have hpos : (0 : ℝ) < A'.card :=
    (div_pos (by exact_mod_cast hA.card_pos) (mul_pos (by norm_num) hQ)).trans_le hlarge'
  refine ⟨A', hsub, Finset.card_pos.mp (by exact_mod_cast hpos), hlarge', ?_⟩
  simpa only [hsame] using hdouble'

/-- The BSG/PFR stopping-stage consequence in the approximate-duality proof:
many sums lying in a small set yield a nonempty polynomially large subset
whose span is polynomially bounded relative to its own size. -/
theorem small_span_subset_of_pair_concentration {E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [Fintype E]
    (A S : Finset E) (hA : A.Nonempty) (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hpairs : (A.card : ℝ) ^ 2 ≤ K * ((A ×ˢ A).filter (fun xy => xy.1 + xy.2 ∈ S)).card)
    (hsmall : (S.card : ℝ) ≤ C * A.card) :
    ∃ B : Finset E, B ⊆ A ∧ B.Nonempty ∧
      (A.card : ℝ) / (32 * (K ^ 2 * C) * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ)) ≤
        (B.card : ℝ) ∧
      (Nat.card (Submodule.span (ZMod 2) (B : Set E)) : ℝ) ≤
        4 * (2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)) ^ (12 : ℕ) * B.card := by
  obtain ⟨A', hsub, hA', hlarge, hdouble⟩ := bsg_subset_of_pair_concentration A S hA K C hK hC hpairs hsmall
  let R : ℝ := 2 ^ (14 : ℕ) * (K ^ 2 * C) ^ (6 : ℕ)
  have hR : 1 ≤ R := by
    have hcard : (A'.card : ℝ) ≤ (A' + A').card := by
      exact_mod_cast Finset.card_le_card_add_left hA'
    have hpos : (0 : ℝ) < A'.card := by exact_mod_cast hA'.card_pos
    change (A' + A').card ≤ R * (A'.card : ℝ) at hdouble
    nlinarith
  obtain ⟨B, hBsub, hBlarge, hBspan⟩ := pfr_small_span_subset A' hA' R hR hdouble
  have hden : 0 < 2 * R ^ (12 : ℕ) := by positivity
  have hKQ : 0 < K ^ 2 * C := mul_pos (sq_pos_of_pos hK) hC
  have hposB : (0 : ℝ) < B.card :=
    (div_pos (by exact_mod_cast hA'.card_pos) hden).trans_le hBlarge
  refine ⟨B, hBsub.trans hsub, Finset.card_pos.mp (by exact_mod_cast hposB), ?_, hBspan⟩
  change (A.card : ℝ) / (32 * (K ^ 2 * C) * R ^ (12 : ℕ)) ≤ (B.card : ℝ)
  calc
    _ = ((A.card : ℝ) / (16 * (K ^ 2 * C))) / (2 * R ^ (12 : ℕ)) := by
      rw [div_div]
      congr 1
      ring
    _ ≤ (A'.card : ℝ) / (2 * R ^ (12 : ℕ)) := (div_le_div_iff_of_pos_right hden).mpr hlarge
    _ ≤ _ := hBlarge

end BinaryAdjacencyRank
