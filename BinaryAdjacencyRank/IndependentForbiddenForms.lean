module
public import BinaryAdjacencyRank.FiniteTupleTargets
public import BinaryAdjacencyRank.JointPivotProbability
public import BinaryAdjacencyRank.ExceptionalSpanWitness
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Independent coefficient rows can all hit the forbidden set only
with the target-count factor |S|^q times the joint pivot probability. -/
theorem independent_forbidden_form_mass_bound (m q : ℕ) {Ω E : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (c : Fin q → Fin m → ZMod 2) (hc : LinearIndependent (ZMod 2) c) (S : Finset E) :
    (∑ ω : Fin m → Ω, if ∀ i, F ω (c i) ∈ S then ∏ j, μ j (ω j) else 0) ≤
      (S.card : ℝ) ^ q * p ^ q := by
  classical
  have hh := finite_joint_target_set_bound (fun ω : Fin m → Ω => ∏ j, μ j (ω j))
    (fun ω i => F ω (c i)) S (p ^ q) (I := Fin q) (by
      intro a
      simp only [hF]
      exact joint_binary_linear_equations_probability q m μ hμ hmass f p hbound c hc a)
  simp only [Fintype.card_fin] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro ω _
  exact (ite_eq_ite _ _ _).mpr trivial

/-- Summing over all independent coefficient witnesses has the explicit
2^(mq)|S|^q p^q cost, before conditioning on the terminal candidate class. -/
theorem independent_forbidden_witness_union_bound (m q : ℕ) {Ω E : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j)) (S : Finset E)
    [DecidablePred (fun ω : Fin m → Ω => ∃ c : Fin q → Fin m → ZMod 2,
      LinearIndependent (ZMod 2) c ∧ ∀ i, F ω (c i) ∈ S)] :
    (∑ ω : Fin m → Ω,
      if ∃ c : Fin q → Fin m → ZMod 2, LinearIndependent (ZMod 2) c ∧ ∀ i, F ω (c i) ∈ S
      then ∏ j, μ j (ω j) else 0) ≤ (2 : ℝ) ^ (m * q) * (S.card : ℝ) ^ q * p ^ q := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  let Bad : (Fin q → Fin m → ZMod 2) → (Fin m → Ω) → Prop :=
    fun c ω => LinearIndependent (ZMod 2) c ∧ ∀ i, F ω (c i) ∈ S
  letI : ∀ c, DecidablePred (Bad c) := fun _ _ => Classical.propDecidable _
  have hs (c : Fin q → Fin m → ZMod 2) :
      (∑ ω, if Bad c ω then w ω else 0) ≤ (S.card : ℝ) ^ q * p ^ q := by
    by_cases hc : LinearIndependent (ZMod 2) c
    · simp only [Bad, hc, true_and]
      exact independent_forbidden_form_mass_bound m q μ hμ hmass f p hbound F hF c hc S
    · simp only [Bad, hc, false_and, ite_false, Finset.sum_const_zero]
      positivity
  have hu := finite_weighted_event_union_bound w
    (fun ω => Finset.prod_nonneg (fun j _ => hμ j (ω j))) Bad
  have hcard : Fintype.card (Fin q → Fin m → ZMod 2) = 2 ^ (m * q) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  calc
    _ ≤ ∑ c : Fin q → Fin m → ZMod 2, ∑ ω, if Bad c ω then w ω else 0 := hu
    _ ≤ ∑ _c : Fin q → Fin m → ZMod 2, (S.card : ℝ) ^ q * p ^ q := Finset.sum_le_sum (fun c _ => hs c)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp only [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Actual exceptional quotient-span dimension has the counted joint-pivot
tail in the original independent physical packet law. -/
theorem exceptional_quotient_span_mass_bound (m q : ℕ) {Ω E B : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup B] [Module (ZMod 2) B] [Module.Finite (ZMod 2) B]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hp : 0 ≤ p)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j)) (S : Finset E)
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] B)
    [DecidablePred (fun ω : Fin m → Ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S})))] :
    (∑ ω : Fin m → Ω, if q ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
      then ∏ j, μ j (ω j) else 0) ≤ (2 : ℝ) ^ (m * q) * (S.card : ℝ) ^ q * p ^ q := by
  classical
  let Bad : (Fin m → Ω) → Prop := fun ω =>
    ∃ c : Fin q → Fin m → ZMod 2, LinearIndependent (ZMod 2) c ∧ ∀ i, F ω (c i) ∈ S
  letI : DecidablePred Bad := fun _ => Classical.propDecidable _
  have hm := finite_weighted_event_mass_mono (fun ω : Fin m → Ω => ∏ j, μ j (ω j))
    (fun ω => Finset.prod_nonneg (fun j _ => hμ j (ω j)))
    (fun ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))) Bad
    (fun ω h => exists_exceptional_coefficient_witnesses π (F ω) (S : Set E) q h)
  exact hm.trans (independent_forbidden_witness_union_bound m q μ hμ hmass f p hp hbound F hF S)

/-- Finite entropy absorption for the counted independent forbidden-form
witnesses, with an explicit remaining exponential rate. -/
theorem forbidden_witness_exponential_budget (m q S : ℕ) (A u c z : ℝ)
    (hS : (S : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ (u - c) * z) :
    (2 : ℝ) ^ (m * q) * (S : ℝ) ^ q * Real.exp (-u * z) ^ q ≤ Real.exp (-c * z * q) := by
  have hpow : (2 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hbase : (2 : ℝ) ^ m * S * Real.exp (-u * z) ≤ Real.exp (-c * z) := by
    rw [hpow]
    calc
      _ ≤ Real.exp ((m : ℝ) * Real.log 2) * Real.exp A * Real.exp (-u * z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp ((m : ℝ) * Real.log 2 + A - u * z) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [hbudget])
  calc
    _ = ((2 : ℝ) ^ m * S * Real.exp (-u * z)) ^ q := by rw [pow_mul, mul_pow, mul_pow]
    _ ≤ Real.exp (-c * z) ^ q := pow_le_pow_left₀ (by positivity) hbase q
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
end BinaryAdjacencyRank
