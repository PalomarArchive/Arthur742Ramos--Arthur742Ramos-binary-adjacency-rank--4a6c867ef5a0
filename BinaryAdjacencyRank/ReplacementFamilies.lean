module
public import BinaryAdjacencyRank.PhysicalCandidateZeroEvent
public import BinaryAdjacencyRank.GenericPacket
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact number of possible requested weight vectors and frozen binary
reference tables, with their physical row and column indices retained. -/
theorem weight_frozen_table_type_card {I J : Type*} [Fintype I] [Fintype J] (m : ℕ) :
    Fintype.card ((I → Fin (m+1)) × (I → J → ZMod 2)) =
      (m+1)^Fintype.card I * 2^(Fintype.card I*Fintype.card J) := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_mul]
  rw [Nat.mul_comm (Fintype.card J) (Fintype.card I)]

/-- The logarithmic entropy of all weight/frozen-table data is exact. -/
theorem weight_frozen_table_exponential_card {I J : Type*} [Fintype I] [Fintype J] (m : ℕ) :
    (Fintype.card ((I → Fin (m+1)) × (I → J → ZMod 2)) : ℝ) =
      Real.exp ((Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
        ((Fintype.card I*Fintype.card J : ℕ) : ℝ)*Real.log 2) := by
  rw [weight_frozen_table_type_card,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast Nat.succ_pos m),Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  push_cast
  rfl

/-- Uniform realization for a finite family of nominal events follows
from the per-event rare-event estimate, even when the desired event is
chosen after observing the physical rows. -/
theorem physical_candidate_finite_family_bound {Ω C A B : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype B]
    (S : Finset Ω) (ν : C → ℝ) (F : Ω → C → A)
    (P : B → Finset A) (allowed : B → Prop) (ε : ℝ) (hε : 0 ≤ ε)
    (hfailure : ∀ b, allowed b → (P b).Nonempty →
      ((S.filter (fun ω => ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ ε) :
    ((S.filter (fun ω => ∃ b, allowed b ∧ (P b).Nonempty ∧
      ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ (Fintype.card B : ℝ)*ε := by
  classical
  let μ : Ω → ℝ := fun ω => if ω ∈ S then 1/(S.card : ℝ) else 0
  let Bad : B → Ω → Prop := fun b ω => allowed b ∧ (P b).Nonempty ∧ ¬∃ c, 0 < ν c ∧ F ω c ∈ P b
  have hμ (ω : Ω) : 0 ≤ μ ω := by dsimp only [μ]; split_ifs <;> positivity
  have hbound (b : B) : (∑ ω, if Bad b ω then μ ω else 0) ≤ ε := by
    by_cases ha : allowed b
    · by_cases hp : (P b).Nonempty
      · simp only [Bad,ha,hp,true_and]
        rw [uniform_bank_event_mass]
        exact hfailure b ha hp
      · simp only [Bad,hp,and_false,false_and,ite_false,Finset.sum_const_zero]
        exact hε
    · simp only [Bad,ha,false_and,ite_false,Finset.sum_const_zero]
      exact hε
  have hu := finite_weighted_event_union_bound μ hμ Bad
  have hh : (∑ ω, if ∃ b, Bad b ω then μ ω else 0) ≤ (Fintype.card B : ℝ)*ε := by
    calc
      _ ≤ ∑ b : B, ∑ ω, if Bad b ω then μ ω else 0 := hu
      _ ≤ ∑ _b : B, ε := Finset.sum_le_sum (fun b _ => hbound b)
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [uniform_bank_event_mass] at hh
  exact hh

/-- Exponentially few weight/table events retain an exponential
simultaneous replacement guarantee. -/
theorem physical_candidate_finite_family_exponential_bound {Ω C A B : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype B]
    (S : Finset Ω) (ν : C → ℝ) (F : Ω → C → A)
    (P : B → Finset A) (allowed : B → Prop) (θ : ℝ)
    (hcard : (Fintype.card B : ℝ) ≤ Real.exp (θ/32))
    (hfailure : ∀ b, allowed b → (P b).Nonempty →
      ((S.filter (fun ω => ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/16)) :
    ((S.filter (fun ω => ∃ b, allowed b ∧ (P b).Nonempty ∧
      ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/32) := by
  apply (physical_candidate_finite_family_bound S ν F P allowed (Real.exp (-θ/16))
    (Real.exp_pos _).le hfailure).trans
  calc
    _ ≤ Real.exp (θ/32)*Real.exp (-θ/16) := mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
end BinaryAdjacencyRank
