module
public import BinaryAdjacencyRank.PacketDegreeAssembly
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Frozen columns retain their reference loads. The surviving columns
inherit the old center with exactly the total requested weight change
spread over their number. -/
theorem replacement_packet_column_bound {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]
    (old new : I → K → ℝ) (w : I → ℝ) (J : Finset K) (Eold Enew : ℝ)
    (hwidth : 0 < ((Jᶜ).card:ℝ)) (hEnew : 0 ≤ Enew)
    (hOld : ∀ k, |(∑ i, old i k)-(Fintype.card I:ℝ)/2| ≤ Eold)
    (hFrozen : ∀ i k, k ∈ J → new i k=old i k)
    (hFree : ∀ k, k ∉ J →
      |(∑ i, new i k)-(∑ i, (w i-∑ j ∈ J, old i j))/((Jᶜ).card:ℝ)| ≤ Enew) :
    ∀ k, |(∑ i, new i k)-(Fintype.card I:ℝ)/2| ≤
      Eold+Enew+|(∑ i, (w i-∑ j, old i j))|/((Jᶜ).card:ℝ) := by
  classical
  let width : ℝ := (Jᶜ).card
  let center : ℝ := (Fintype.card I:ℝ)/2
  let oldMean := (∑ i, ((∑ j, old i j)-∑ j ∈ J, old i j))/width
  let newMean := (∑ i, (w i-∑ j ∈ J, old i j))/width
  let change := ∑ i, (w i-∑ j, old i j)
  have hmean : newMean-oldMean=change/width := by
    dsimp only [newMean,oldMean,change]
    rw [← sub_div,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit (i : I) : (∑ j, old i j)-(∑ j ∈ J, old i j)=∑ j ∈ Jᶜ, old i j := by
    have hh := Finset.sum_add_sum_compl J (old i)
    linarith only [hh]
  have hnum : (∑ i, ((∑ j, old i j)-∑ j ∈ J, old i j))-width*center=
      ∑ j ∈ Jᶜ, ((∑ i, old i j)-center) := by
    simp_rw [hsplit]
    rw [Finset.sum_comm,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have hnumBound : |(∑ i, ((∑ j, old i j)-∑ j ∈ J, old i j))-width*center| ≤ width*Eold := by
    rw [hnum]
    calc
      _ ≤ ∑ j ∈ Jᶜ, |(∑ i, old i j)-center| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Jᶜ, Eold := Finset.sum_le_sum (fun j _ => hOld j)
      _ = width*Eold := by simp only [Finset.sum_const,nsmul_eq_mul,width]
  have hold : |oldMean-center| ≤ Eold := by
    have he : oldMean-center=((∑ i, ((∑ j, old i j)-∑ j ∈ J, old i j))-width*center)/width := by
      dsimp only [oldMean]
      field_simp [show width ≠ 0 from ne_of_gt hwidth]
    rw [he,abs_div,abs_of_pos hwidth]
    exact (div_le_iff₀ hwidth).mpr (by simpa only [mul_comm] using hnumBound)
  intro k
  by_cases hk : k ∈ J
  · have he : (∑ i, new i k)=∑ i, old i k :=
      Finset.sum_congr rfl (fun i _ => hFrozen i k hk)
    rw [he]
    have hd : 0 ≤ |change|/width := div_nonneg (abs_nonneg _) hwidth.le
    have hh := hOld k
    change |(∑ i, old i k)-center| ≤ Eold+Enew+|change|/width
    linarith only [hh,hEnew,hd]
  · exact replacement_column_center_bound oldMean newMean (∑ i, new i k) center change width
      Eold Enew hwidth hmean hold (hFree k hk)
end BinaryAdjacencyRank
