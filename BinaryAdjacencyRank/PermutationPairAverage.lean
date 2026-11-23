module

public import BinaryAdjacencyRank.Foundations
public import Mathlib.Logic.Equiv.Fintype

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A permutation can carry any two distinct positions to any other two
distinct positions. The proof extends a two-point partial bijection. -/
theorem exists_permutation_on_two_points {I : Type*} (a b c d : I)
    (hab : a ≠ b) (hcd : c ≠ d) : ∃ σ : Equiv.Perm I, σ a = c ∧ σ b = d := by
  let f : Bool → I := fun u => if u then a else b
  let g : Bool → I := fun u => if u then c else d
  have hf : Function.Injective f := by
    intro u v h
    cases u <;> cases v <;> simp_all [f]
  have hg : Function.Injective g := by
    intro u v h
    cases u <;> cases v <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨σ, by simpa [f, g] using hσ true, by simpa [f, g] using hσ false⟩

/-- Uniform permutations give a uniform ordered pair of distinct images,
recorded as a division-free identity valid for any real pair statistic with
zero diagonal. -/
theorem permutation_pair_sum_identity {I : Type*} [Fintype I] [DecidableEq I]
    (H : I → I → ℝ) (hdiag : ∀ i, H i i = 0) (a b : I) (hab : a ≠ b) :
    (((Fintype.card I) * (Fintype.card I - 1) : ℕ) : ℝ) *
      (∑ σ : Equiv.Perm I, H (σ a) (σ b)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * (∑ i : I, ∑ j : I, H i j) := by
  classical
  let T := ∑ σ : Equiv.Perm I, H (σ a) (σ b)
  have hentry (i j : I) : (∑ σ : Equiv.Perm I, H (σ i) (σ j)) = if i = j then 0 else T := by
    by_cases hij : i = j
    · subst j
      simp only [hdiag, Finset.sum_const_zero, ite_true]
    · obtain ⟨ρ, hρa, hρb⟩ := exists_permutation_on_two_points a b i j hab hij
      have hh := Equiv.sum_comp (Equiv.mulRight ρ)
        (fun σ : Equiv.Perm I => H (σ a) (σ b))
      change (∑ σ : Equiv.Perm I, H ((σ * ρ) a) ((σ * ρ) b)) = T at hh
      simp only [Equiv.Perm.mul_apply, hρa, hρb] at hh
      simpa only [hij, ite_false] using hh
  have hrow (i : I) : (∑ j : I, if i = j then (0 : ℝ) else T) =
      ((Fintype.card I - 1 : ℕ) : ℝ) * T := by
    have heq : (Finset.univ.filter (fun j : I => ¬i = j)) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ne_comm
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, heq]
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
  have htotal : (∑ i : I, ∑ j : I, ∑ σ : Equiv.Perm I, H (σ i) (σ j)) =
      (Fintype.card (Equiv.Perm I) : ℝ) * (∑ i : I, ∑ j : I, H i j) := by
    calc
      _ = ∑ i : I, ∑ σ : Equiv.Perm I, ∑ j : I, H (σ i) (σ j) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
      _ = ∑ σ : Equiv.Perm I, ∑ i : I, ∑ j : I, H (σ i) (σ j) := Finset.sum_comm
      _ = ∑ _σ : Equiv.Perm I, (∑ i : I, ∑ j : I, H i j) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        have hinner (i : I) : (∑ j : I, H (σ i) (σ j)) = ∑ j : I, H (σ i) j :=
          Equiv.sum_comp σ (fun j => H (σ i) j)
        simp_rw [hinner]
        exact Equiv.sum_comp σ (fun i => ∑ j : I, H i j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [show (∑ i : I, ∑ j : I, ∑ σ : Equiv.Perm I, H (σ i) (σ j)) =
      (((Fintype.card I) * (Fintype.card I - 1) : ℕ) : ℝ) * T by
    simp only [hentry, hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
    ring] at htotal
  exact htotal

end BinaryAdjacencyRank
