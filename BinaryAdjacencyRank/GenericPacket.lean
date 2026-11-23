module
public import BinaryAdjacencyRank.JointPivotProbability
public import BinaryAdjacencyRank.ProtectedSumsetCount
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000

/-- An event consisting of b image atoms has at most b times the atom mass. -/
theorem finite_image_event_mass_bound {Ω A : Type*} [Fintype Ω] [DecidableEq A]
    (μ : Ω → ℝ) (f : Ω → A) (B : Finset A) (p : ℝ)
    (h : ∀ a, (∑ x, if f x = a then μ x else 0) ≤ p) :
    (∑ x, if f x ∈ B then μ x else 0) ≤ (B.card : ℝ) * p := by
  classical
  calc
    _ = ∑ x : Ω, ∑ a ∈ B, if f x = a then μ x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    _ = ∑ a ∈ B, ∑ x : Ω, if f x = a then μ x else 0 := Finset.sum_comm
    _ ≤ ∑ _a ∈ B, p := Finset.sum_le_sum (fun a _ => h a)
    _ = _ := by simp

/-- Finite weighted union bound for arbitrarily dependent events. -/
theorem finite_weighted_event_union_bound {K Ω : Type*} [Fintype K] [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (E : K → Ω → Prop)
    [∀ k, DecidablePred (E k)] [DecidablePred (fun x => ∃ k, E k x)] :
    (∑ x, if ∃ k, E k x then μ x else 0) ≤
      ∑ k : K, ∑ x : Ω, if E k x then μ x else 0 := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : ∃ k, E k x
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := h
    have hh := Finset.single_le_sum (f := fun k => if E k x then μ x else 0)
      (fun j _ => by split_ifs; exact hμ x; rfl) (Finset.mem_univ k)
    simpa only [hk, ite_true] using hh
  · rw [if_neg h]
    exact Finset.sum_nonneg (fun k _ => by split_ifs; exact hμ x; rfl)

/-- Any nonzero binary combination of independent physical form values
has the same upper atom bound as one position. -/
theorem nonzero_binary_combination_atom_bound (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (c : Fin m → ZMod 2) (hc : c ≠ 0) (a : E) :
    (∑ ω : Fin m → Ω, if (∑ j, c j • f j (ω j)) = a then ∏ j, μ j (ω j) else 0) ≤ p := by
  classical
  have hr : LinearIndependent (ZMod 2) (fun _ : Fin 1 => c) := linearIndependent_unique_iff.mpr hc
  have hh := joint_binary_linear_equations_probability 1 m μ hμ hmass f p hbound
    (fun _ : Fin 1 => c) hr (fun _ => a)
  simpa only [Fin.forall_fin_one, pow_one] using hh

/-- Outside the exceptional event of mass at most 2^m|B|p, every nonzero
binary packet combination avoids the complete forbidden form set. -/
theorem generic_packet_exception_probability (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (B : Finset E)
    [DecidablePred (fun ω : Fin m → Ω =>
      ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B)] :
    (∑ ω : Fin m → Ω,
      if ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B
      then ∏ j, μ j (ω j) else 0) ≤ (2 : ℝ) ^ m * B.card * p := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  let Ebad : (Fin m → ZMod 2) → (Fin m → Ω) → Prop :=
    fun c ω => c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B
  letI : ∀ c, DecidablePred (Ebad c) := fun _ _ => Classical.propDecidable _
  have hsingle (c : Fin m → ZMod 2) :
      (∑ ω : Fin m → Ω, if Ebad c ω then w ω else 0) ≤ (B.card : ℝ) * p := by
    by_cases hc : c = 0
    · simp only [Ebad, hc, ne_self_iff_false, false_and, ite_false, Finset.sum_const_zero]
      positivity
    · simp only [Ebad, ne_eq, hc, not_false_eq_true, true_and]
      exact finite_image_event_mass_bound w (fun ω => ∑ j, c j • f j (ω j)) B p
        (fun a => nonzero_binary_combination_atom_bound m μ hμ hmass f p hbound c hc a)
  have hu := finite_weighted_event_union_bound w
    (fun ω => Finset.prod_nonneg (fun j _ => hμ j (ω j))) Ebad
  calc
    _ ≤ ∑ c : Fin m → ZMod 2, ∑ ω : Fin m → Ω, if Ebad c ω then w ω else 0 := hu
    _ ≤ ∑ _c : Fin m → ZMod 2, (B.card : ℝ) * p := Finset.sum_le_sum (fun c _ => hsingle c)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Under the explicit entropy budget, the probability of a nongeneric
physical packet is exponentially small in z. -/
theorem generic_packet_exception_exp_probability (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (A u z : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (B : Finset E) (hB : (B.card : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ u * z / 2)
    [DecidablePred (fun ω : Fin m → Ω =>
      ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B)] :
    (∑ ω : Fin m → Ω,
      if ∃ c : Fin m → ZMod 2, c ≠ 0 ∧ (∑ j, c j • f j (ω j)) ∈ B
      then ∏ j, μ j (ω j) else 0) ≤ Real.exp (-u * z / 2) := by
  exact (generic_packet_exception_probability m μ hμ hmass f (Real.exp (-u * z))
    (Real.exp_pos _).le hbound B).trans (packet_exception_exponential_budget m B.card A u z hB hbudget)
end BinaryAdjacencyRank
