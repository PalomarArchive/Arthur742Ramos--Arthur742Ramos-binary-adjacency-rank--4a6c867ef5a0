module
public import BinaryAdjacencyRank.ReplacementFamilies
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The source weight/table entropy budget makes simultaneous realization
valid even for weights and frozen tables selected after seeing the rows. -/
theorem uniform_weight_table_replacement_bound {Ω C A I J : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype C] [Fintype I] [Fintype J]
    (m : ℕ) (S : Finset Ω) (ν : C → ℝ) (F : Ω → C → A)
    (P : ((I → Fin (m+1)) × (I → J → ZMod 2)) → Finset A) (θ : ℝ)
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*Fintype.card J : ℕ) : ℝ)*Real.log 2 ≤ θ/32)
    (hfailure : ∀ b, (P b).Nonempty →
      ((S.filter (fun ω => ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/16)) :
    ((S.filter (fun ω => ∃ b, (P b).Nonempty ∧
      ¬∃ c, 0 < ν c ∧ F ω c ∈ P b)).card : ℝ)/S.card ≤ Real.exp (-θ/32) := by
  have hcard : (Fintype.card ((I → Fin (m+1)) × (I → J → ZMod 2)) : ℝ) ≤ Real.exp (θ/32) := by
    rw [weight_frozen_table_exponential_card]
    exact Real.exp_le_exp.mpr hentropy
  have hh := physical_candidate_finite_family_exponential_bound S ν F P (fun _ => True) θ hcard
    (fun b _ => hfailure b)
  simpa only [true_and] using hh
end BinaryAdjacencyRank
