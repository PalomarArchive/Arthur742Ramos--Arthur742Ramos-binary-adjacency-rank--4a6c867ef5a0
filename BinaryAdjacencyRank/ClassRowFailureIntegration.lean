module
public import BinaryAdjacencyRank.ConditionalRectangleFactorization
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Integrate a uniform row failure estimate over an actual candidate
class with constant row-conditioning event. Zero-mass candidates and empty
row fibres are handled by the same inequality, without a density loss. -/
theorem constant_class_counting_row_failure_bound {Ω X : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (S : Finset Ω) (T : Finset X)
    (E bad : Ω → X → Prop) (rowBad : X → Prop) (ε : ℝ)
    (hE : ∀ ω ∈ S, ∀ x, E ω x ↔ x ∈ T)
    (hbad : ∀ ω ∈ S, 0 < μ ω → ∀ x ∈ T, bad ω x → rowBad x)
    (hrows : ((T.filter rowBad).card:ℝ) ≤ ε*(T.card:ℝ)) :
    (∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 ∧ bad p.1 p.2 then μ p.1 else 0) ≤
      ε*(∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1 else 0) := by
  classical
  have hSsum : (∑ ω : Ω, if ω ∈ S then μ ω else 0) = ∑ ω ∈ S, μ ω := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  have hTsum : (∑ x : X, if x ∈ T then (1:ℝ) else 0) = (T.card:ℝ) := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hBsum : (∑ x : X, if x ∈ T ∧ rowBad x then (1:ℝ) else 0) = ((T.filter rowBad).card:ℝ) := by
    have heq : Finset.univ.filter (fun x => x ∈ T ∧ rowBad x) = T.filter rowBad := by ext x; simp
    rw [← Finset.sum_filter,heq]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  have hpoint (ω : Ω) (x : X) :
      (if ω ∈ S ∧ E ω x ∧ bad ω x then μ ω else 0) ≤
        (if ω ∈ S then μ ω else 0)*(if x ∈ T ∧ rowBad x then (1:ℝ) else 0) := by
    by_cases hω : ω ∈ S
    · by_cases hx : x ∈ T
      · have hEx := (hE ω hω x).mpr hx
        by_cases hb : bad ω x
        · by_cases hm : 0 < μ ω
          · have hBx := hbad ω hω hm x hx hb
            simp only [hω,hEx,hb,hx,hBx,and_self,ite_true,mul_one,le_refl]
          · have hm₀ : μ ω=0 := le_antisymm (le_of_not_gt hm) (hμ ω)
            simp only [hm₀,ite_self,zero_mul,le_refl]
        · simp only [hω,hEx,hb,true_and,and_false,ite_false,ite_true]
          split_ifs <;> simp only [mul_one,mul_zero] <;> first | exact hμ ω | exact le_rfl
      · have hEx : ¬E ω x := fun h => hx ((hE ω hω x).mp h)
        simp only [hEx,hx,false_and,and_false,ite_false,mul_zero,le_refl]
    · simp only [hω,false_and,ite_false,zero_mul,le_refl]
  have htotal (ω : Ω) (x : X) :
      (if ω ∈ S ∧ E ω x then μ ω else 0) =
        (if ω ∈ S then μ ω else 0)*(if x ∈ T then (1:ℝ) else 0) := by
    by_cases hω : ω ∈ S
    · by_cases hx : x ∈ T
      · simp only [hω,hx,(hE ω hω x).mpr hx,and_self,ite_true,mul_one]
      · have hEx : ¬E ω x := fun h => hx ((hE ω hω x).mp h)
        simp only [hω,hx,hEx,true_and,ite_false,ite_true,mul_zero]
    · simp only [hω,false_and,ite_false,zero_mul]
  have hZ : (∑ p : Ω × X, if p.1 ∈ S ∧ E p.1 p.2 then μ p.1 else 0) =
      (∑ ω ∈ S, μ ω)*(T.card:ℝ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [htotal]
    rw [← Finset.sum_mul_sum,hSsum,hTsum]
  calc
    _ ≤ ∑ p : Ω × X, (if p.1 ∈ S then μ p.1 else 0)*
        (if p.2 ∈ T ∧ rowBad p.2 then (1:ℝ) else 0) := Finset.sum_le_sum (fun p _ => hpoint p.1 p.2)
    _ = (∑ ω ∈ S, μ ω)*((T.filter rowBad).card:ℝ) := by
      rw [Fintype.sum_prod_type]
      change (∑ ω : Ω, ∑ x : X, (if ω ∈ S then μ ω else 0)*
        (if x ∈ T ∧ rowBad x then (1:ℝ) else 0)) = _
      rw [← Finset.sum_mul_sum,hSsum,hBsum]
    _ ≤ (∑ ω ∈ S, μ ω)*(ε*(T.card:ℝ)) :=
      mul_le_mul_of_nonneg_left hrows (Finset.sum_nonneg (fun ω _ => hμ ω))
    _ = _ := by rw [hZ]; ring

/-- The fixed original packet-sum record makes the actual zero-sum and
additional row-trace conditioning constant throughout the candidate class.
Uniform row failure therefore integrates with no comparison loss. -/
theorem sum_record_trace_row_failure_bound {Ω X V : Type*}
    [Fintype Ω] [Fintype X] [DecidableEq Ω] [DecidableEq X] [AddCommGroup V]
    (μ : Ω → ℝ) (hμ : ∀ ω, 0 ≤ μ ω) (S : Finset Ω)
    (f : Ω → V) (g : X → V) (W v : V) (P rowBad : X → Prop) (bad : Ω → X → Prop)
    (hrecord : ∀ ω ∈ S, f ω=W) (ε : ℝ)
    (hbad : ∀ ω ∈ S, 0 < μ ω → ∀ x ∈ Finset.univ.filter (fun x => g x=v-W ∧ P x),
      bad ω x → rowBad x)
    (hrows : (((Finset.univ.filter (fun x => g x=v-W ∧ P x)).filter rowBad).card:ℝ) ≤
      ε*((Finset.univ.filter (fun x => g x=v-W ∧ P x)).card:ℝ)) :
    (∑ p : Ω × X, if p.1 ∈ S ∧ f p.1+g p.2=v ∧ P p.2 ∧ bad p.1 p.2 then μ p.1 else 0) ≤
      ε*(∑ p : Ω × X, if p.1 ∈ S ∧ f p.1+g p.2=v ∧ P p.2 then μ p.1 else 0) := by
  classical
  have hE : ∀ ω ∈ S, ∀ x, (f ω+g x=v ∧ P x) ↔
      x ∈ Finset.univ.filter (fun x => g x=v-W ∧ P x) := by
    intro ω hω x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,hrecord ω hω]
    constructor
    · rintro ⟨h,hP⟩
      exact ⟨(eq_sub_iff_add_eq).mpr (by simpa only [add_comm] using h),hP⟩
    · rintro ⟨h,hP⟩
      exact ⟨by simpa only [add_comm] using (eq_sub_iff_add_eq).mp h,hP⟩
  have hh := constant_class_counting_row_failure_bound μ hμ S
    (Finset.univ.filter (fun x => g x=v-W ∧ P x)) (fun ω x => f ω+g x=v ∧ P x)
    bad rowBad ε hE hbad hrows
  convert hh using 1
  · apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> first | rfl | tauto
  · apply congrArg (fun t : ℝ => ε*t)
    apply Finset.sum_congr rfl
    intro p _
    split_ifs <;> first | rfl | tauto
end BinaryAdjacencyRank
