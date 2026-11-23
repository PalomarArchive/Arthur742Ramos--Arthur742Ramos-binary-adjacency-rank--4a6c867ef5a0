module
public import BinaryAdjacencyRank.GenericPacket
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Nongeneric packet mass and all record/refinement discard masses
transfer together to the actual reference law under its density bound. -/
theorem reference_packet_discard_bound {Ω Rec : Type*} [Fintype Ω] [Fintype Rec]
    [DecidableEq Ω] (w ν : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (A : Finset Ω) (rec : Ω → Rec) (R : Rec → Finset Ω)
    (C η ζ : ℝ) (hC : 0 ≤ C) (hν : ∀ ω, ν ω ≤ C*w ω)
    (hA : (∑ ω, if ω ∉ A then w ω else 0) ≤ η)
    (hR : (∑ c : Rec, ∑ ω ∈ R c, w ω) ≤ ζ) :
    (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ C*(η+ζ) := by
  classical
  have hsum₀ (ω : Ω) : 0 ≤ ∑ c : Rec, if ω ∈ R c then w ω else 0 :=
    Finset.sum_nonneg (fun c _ => by split_ifs; exact hw ω; rfl)
  have hfibre (ω : Ω) (hω : ω ∈ R (rec ω)) : w ω ≤ ∑ c : Rec, if ω ∈ R c then w ω else 0 := by
    have hh := Finset.single_le_sum (f := fun c => if ω ∈ R c then w ω else 0)
      (fun c _ => by split_ifs; exact hw ω; rfl) (Finset.mem_univ (rec ω))
    simpa only [hω,ite_true] using hh
  have hpoint (ω : Ω) : (if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤
      C*((if ω ∉ A then w ω else 0)+(∑ c : Rec, if ω ∈ R c then w ω else 0)) := by
    by_cases hω : ω ∉ A
    · have hh : w ω ≤ w ω+(∑ c : Rec, if ω ∈ R c then w ω else 0) := by linarith only [hsum₀ ω]
      rw [if_pos (Or.inl hω),if_pos hω]
      exact (hν ω).trans (mul_le_mul_of_nonneg_left hh hC)
    · by_cases hRω : ω ∈ R (rec ω)
      · rw [if_pos (Or.inr hRω),if_neg hω,zero_add]
        exact (hν ω).trans (mul_le_mul_of_nonneg_left (hfibre ω hRω) hC)
      · rw [if_neg (not_or.mpr ⟨hω,hRω⟩),if_neg hω,zero_add]
        exact mul_nonneg hC (hsum₀ ω)
  have hbig : (∑ ω : Ω, ((if ω ∉ A then w ω else 0)+(∑ c : Rec, if ω ∈ R c then w ω else 0))) =
      (∑ ω, if ω ∉ A then w ω else 0)+(∑ c : Rec, ∑ ω ∈ R c, w ω) := by
    rw [Finset.sum_add_distrib,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  calc
    _ ≤ ∑ ω, C*((if ω ∉ A then w ω else 0)+(∑ c : Rec, if ω ∈ R c then w ω else 0)) :=
      Finset.sum_le_sum (fun ω _ => hpoint ω)
    _ = C*((∑ ω, if ω ∉ A then w ω else 0)+(∑ c : Rec, ∑ ω ∈ R c, w ω)) := by
      rw [← Finset.mul_sum,hbig]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hA hR) hC
end BinaryAdjacencyRank
