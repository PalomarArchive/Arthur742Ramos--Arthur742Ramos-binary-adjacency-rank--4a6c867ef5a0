module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Simultaneous packet replacements correct every ordinary degree when
each non-own packet preserves its exterior load. -/
theorem simultaneous_packet_ordinary_degrees {I J : Type*} [Fintype J] [DecidableEq J]
    (group : I → J) (fixed : I → ℕ) (oldLoad newLoad : I → J → ℕ) (d : ℕ)
    (hfeasible : ∀ i, fixed i+(∑ j, oldLoad i j) ≤ oldLoad i (group i)+d)
    (hown : ∀ i, newLoad i (group i) = oldLoad i (group i)+d-(fixed i+(∑ j, oldLoad i j)))
    (hexterior : ∀ i j, j ≠ group i → newLoad i j = oldLoad i j) :
    ∀ i, fixed i+(∑ j, newLoad i j) = d := by
  intro i
  have ho := Finset.sum_erase_add (Finset.univ : Finset J) (oldLoad i) (Finset.mem_univ (group i))
  have hn := Finset.sum_erase_add (Finset.univ : Finset J) (newLoad i) (Finset.mem_univ (group i))
  have he : (∑ j ∈ (Finset.univ : Finset J).erase (group i), newLoad i j) =
      ∑ j ∈ (Finset.univ : Finset J).erase (group i), oldLoad i j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact hexterior i j (Finset.mem_erase.mp hj).1
  have hf := hfeasible i
  have hw := hown i
  omega

/-- The total change in requested own-packet weights is exactly the
ordinary group's total degree defect. -/
theorem requested_packet_total_change {I : Type*} [Fintype I]
    (b degree : I → ℕ) (d : ℕ) (hfeasible : ∀ i, degree i ≤ b i+d) :
    (∑ i, (((b i+d-degree i : ℕ) : ℤ)-(b i : ℤ))) = ∑ i, ((d : ℤ)-degree i) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_sub (hfeasible i),Nat.cast_add]
  ring

/-- A concentrated sliced column has the source new center after the
group's total weight change is divided over its surviving columns. -/
theorem replacement_column_center_bound (oldMean newMean load center change width Eold Enew : ℝ)
    (hwidth : 0 < width) (hmean : newMean-oldMean = change/width)
    (hold : |oldMean-center| ≤ Eold) (hnew : |load-newMean| ≤ Enew) :
    |load-center| ≤ Eold+Enew+|change|/width := by
  have heq : load-center = (load-newMean)+(newMean-oldMean)+(oldMean-center) := by ring
  rw [heq]
  have ht := abs_add_le ((load-newMean)+(newMean-oldMean)) (oldMean-center)
  have hs := abs_add_le (load-newMean) (newMean-oldMean)
  rw [hmean,abs_div,abs_of_pos hwidth] at hs
  rw [hmean] at ht ⊢
  linarith only [ht,hs,hold,hnew]
end BinaryAdjacencyRank
