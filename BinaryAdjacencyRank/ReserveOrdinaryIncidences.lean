module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual transfer, paired-panel and fixed-vertex ordinary-neighbor
requirements give exactly the incidence total in source equation (4.2). -/
theorem reserve_ordinary_incidence_total {J : Type*} [Fintype J]
    (t capacity fixed d : ℕ) (ht : Even t) (htd : t ≤ d) (p q : J → ℕ)
    (hp : ∀ j, p j ≤ d) (hq : ∀ j, q j ≤ d) :
    ((2*capacity : ℕ) : ℝ)*((d-t/2 : ℕ) : ℝ)+
      (∑ j, (2*(p j : ℝ)*((d-q j : ℕ) : ℝ)+2*(q j : ℝ)*((d-p j : ℕ) : ℝ)))+
      (fixed : ℝ)*((d-t : ℕ) : ℝ) =
        ((2*capacity+(∑ j, 2*(p j+q j))+fixed : ℕ) : ℝ)*d-
          ((2*capacity : ℕ) : ℝ)*(t : ℝ)/2-2*(∑ j, 2*(p j : ℝ)*q j)-(fixed : ℝ)*t := by
  have hhalf : ((t/2 : ℕ) : ℝ) = (t : ℝ)/2 := by
    obtain ⟨a,ha⟩ := ht
    have he : t/2 = a := by omega
    rw [he]
    have hh : (t : ℝ) = (a : ℝ)+a := by exact_mod_cast ha
    linarith only [hh]
  have hhalfle : t/2 ≤ d := (Nat.div_le_self t 2).trans htd
  have hpcast (j : J) : ((d-p j : ℕ) : ℝ) = (d : ℝ)-p j := Nat.cast_sub (hp j)
  have hqcast (j : J) : ((d-q j : ℕ) : ℝ) = (d : ℝ)-q j := Nat.cast_sub (hq j)
  simp_rw [hpcast,hqcast,Nat.cast_sub htd,Nat.cast_sub hhalfle,hhalf]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
  have hsum : (∑ j, (2*(p j : ℝ)*((d : ℝ)-q j)+2*(q j : ℝ)*((d : ℝ)-p j))) =
      (∑ j, 2*((p j : ℝ)+q j))*(d : ℝ)-2*(∑ j, 2*(p j : ℝ)*q j) := by
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hsum]
  ring
end BinaryAdjacencyRank
