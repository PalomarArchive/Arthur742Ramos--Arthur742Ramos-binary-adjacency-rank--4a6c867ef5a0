module
public import BinaryAdjacencyRank.SphereParity
public import Mathlib.Logic.Equiv.Sum
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Partition a coordinate sum into the frozen set and its actual complement. -/
theorem finite_coordinate_partition_sum {C M : Type*} [Fintype C] [DecidableEq C]
    [AddCommMonoid M] (J : Finset C) (f : C → M) :
    (∑ l : C, f l) = (∑ l : J, f l.val)+(∑ l : {l : C // l ∉ J}, f l.val) := by
  classical
  let e : J ⊕ {l : C // l ∉ J} ≃ C := Equiv.sumCompl (fun l => l ∈ J)
  have hh := Equiv.sum_comp e f
  rw [Fintype.sum_sum_type] at hh
  exact hh.symm

/-- Restore the frozen table while preserving free code tests and the
exact requested total row weight. -/
theorem exists_frozen_word_extension {C : Type*} [Fintype C] [DecidableEq C]
    (J : Finset C) (u : C → ZMod 2) (x : {l : C // l ∉ J} → ZMod 2) :
    ∃ y : C → ZMod 2, (∀ l ∈ J, y l = u l) ∧
      (∀ l : {l : C // l ∉ J}, y l.val = x l) ∧
      (Finset.univ.filter (fun l => y l = 1)).card = (J.filter (fun l => u l = 1)).card+
        (Finset.univ.filter (fun l => x l = 1)).card ∧
      ∀ v : C → ZMod 2,
        (∑ l : {l : C // l ∉ J}, v l.val*x l) = (∑ l : {l : C // l ∉ J}, v l.val*u l.val) →
          (∑ l : C, v l*y l) = ∑ l : C, v l*u l := by
  classical
  let y : C → ZMod 2 := fun l => if h : l ∈ J then u l else x ⟨l,h⟩
  have hJ (l : C) (hl : l ∈ J) : y l = u l := by dsimp only [y]; rw [dif_pos hl]
  have hfree (l : {l : C // l ∉ J}) : y l.val = x l := by dsimp only [y]; rw [dif_neg l.property]
  refine ⟨y,hJ,hfree,?_,?_⟩
  · have hsum (z : C → ZMod 2) : (Finset.univ.filter (fun l => z l = 1)).card =
        ∑ l : C, if z l = 1 then (1 : ℕ) else 0 := (Finset.sum_boole _ _).symm
    rw [hsum y,finite_coordinate_partition_sum J]
    have hfrozen (l : J) : (if y l.val = 1 then (1 : ℕ) else 0) =
        if u l.val = 1 then 1 else 0 := by rw [hJ l.val l.property]
    simp_rw [hfrozen,hfree]
    rw [Finset.sum_coe_sort J (fun l : C => if u l = 1 then (1 : ℕ) else 0),
      Finset.sum_boole,Finset.sum_boole]
    simp only [Nat.cast_id]
  · intro v hv
    rw [finite_coordinate_partition_sum J (fun l => v l*y l),
      finite_coordinate_partition_sum J (fun l => v l*u l)]
    have hfrozen (l : J) : v l.val*y l.val = v l.val*u l.val := by rw [hJ l.val l.property]
    simp_rw [hfrozen,hfree]
    rw [hv]

/-- A small deleted coordinate set preserves the central quarter range
when subtracting its frozen one bits from a requested central row weight. -/
theorem frozen_adjusted_weight_central (n d w f : ℕ)
    (hsmall : (d : ℝ) ≤ (n : ℝ)/12) (hf : f ≤ d)
    (hlo : (n : ℝ)/3 ≤ w) (hhi : (w : ℝ) ≤ 2*n/3) :
    f ≤ w ∧ ((n-d : ℕ) : ℝ)/4 ≤ (w-f : ℕ) ∧
      ((w-f : ℕ) : ℝ) ≤ 3*(n-d : ℕ)/4 := by
  have hfR : (f : ℝ) ≤ d := by exact_mod_cast hf
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hdn : d ≤ n := by exact_mod_cast (show (d : ℝ) ≤ n by linarith only [hsmall,hnR])
  have hfw : f ≤ w := by exact_mod_cast (show (f : ℝ) ≤ w by linarith only [hfR,hsmall,hlo,hnR])
  refine ⟨hfw,?_,?_⟩ <;> rw [Nat.cast_sub hfw,Nat.cast_sub hdn] <;>
    linarith only [hfR,hsmall,hlo,hhi,hnR]

/-- Cardinality of a surviving-coordinate predicate is its literal
original-coordinate count outside the deleted set. -/
theorem surviving_coordinate_filter_card {C : Type*} [Fintype C] [DecidableEq C]
    (J : Finset C) (P : C → Prop) [DecidablePred P] :
    ((Finset.univ : Finset {l : C // l ∉ J}).filter (fun l => P l.val)).card =
      ((Finset.univ \ J).filter P).card := by
  classical
  apply Finset.card_bij (fun l _ => l.val)
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,l.property⟩,(Finset.mem_filter.mp hl).2⟩
  · intro l _ l' _ h
    exact Subtype.ext h
  · intro l hl
    have hlJ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hl).1).2
    refine ⟨⟨l,hlJ⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2⟩,rfl⟩
/-- The number of surviving coordinates is exactly the original length
minus the number frozen. -/
theorem surviving_coordinate_card {C : Type*} [Fintype C] [DecidableEq C] (J : Finset C) :
    Fintype.card {l : C // l ∉ J} = Fintype.card C-J.card := by
  have hh := finite_coordinate_partition_sum J (fun _ : C => (1 : ℕ))
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_coe,Nat.cast_id] at hh
  omega

/-- Subtracting the frozen bits preserves the required parity of the
reference row on the surviving coordinates. -/
theorem frozen_adjusted_reference_parity {C : Type*} [Fintype C] [DecidableEq C]
    (J : Finset C) (u : C → ZMod 2) (w : ℕ) (hu : (∑ l : C, u l) = (w : ZMod 2))
    (hfw : (J.filter (fun l => u l = 1)).card ≤ w) :
    (∑ l : {l : C // l ∉ J}, u l.val) = ((w-(J.filter (fun l => u l = 1)).card : ℕ) : ZMod 2) := by
  have hfixed : (∑ l : J, u l.val) = ((J.filter (fun l => u l = 1)).card : ZMod 2) := by
    rw [Finset.sum_coe_sort J u]
    calc
      _ = ∑ l ∈ J, if u l = 1 then (1 : ZMod 2) else 0 := by simp only [binary_one_indicator]
      _ = _ := Finset.sum_boole _ _
  rw [Nat.cast_sub hfw]
  apply (eq_sub_iff_add_eq).mpr
  rw [← hfixed,← hu,finite_coordinate_partition_sum J u]
  exact add_comm _ _
end BinaryAdjacencyRank
