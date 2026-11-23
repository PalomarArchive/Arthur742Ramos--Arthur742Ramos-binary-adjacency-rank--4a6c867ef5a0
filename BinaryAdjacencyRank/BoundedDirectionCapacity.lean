module
public import BinaryAdjacencyRank.BoundedBalancedDirections
public import BinaryAdjacencyRank.IntegerTransferReserveSize
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A fixed balanced direction list has bounded integer capacities of
selected size O(M sqrt(t)), simultaneously for every bounded zero-sum target. -/
theorem exists_uniform_balanced_direction_capacity :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, Even (n+1) →
      ∃ (J : ℕ) (v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ),
        (J : ℝ) ≤ B*(n+1) ∧
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧ (∀ j, ∑ i, v j i = 0) ∧
        ∀ M : ℝ, ((n+1 : ℕ) : ℝ) ≤ M →
          ((n+1 : ℕ) : ℝ)*Real.sqrt (Real.log (4*((n+1 : ℕ) : ℝ)+4)) ≤ M →
          ∃ cap : (Fin J ⊕ Fin n) → ℕ,
            ((2*(∑ j, cap j) : ℕ) : ℝ) ≤ B*M*Real.sqrt (n+1 : ℕ) ∧
            ∀ u : Fin (n+1) → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
              ∃ coeff : (Fin J ⊕ Fin n) → ℤ, (∀ j, |coeff j| ≤ (cap j : ℤ)) ∧
                ∀ i, u i = ∑ j, coeff j*v j i := by
  classical
  obtain ⟨C,c,hC,hc,hdir⟩ := exists_uniform_bounded_balanced_directions
  let A : ℝ := 2*(C/c+2*Real.sqrt C+C+1)
  let B := max C A
  have hB : 0 < B := hC.trans_le (le_max_left C A)
  refine ⟨B,hB,?_⟩
  intro n hn
  obtain ⟨J,v,hJ,hJsize,hv,hzero,hrep⟩ := hdir n hn
  refine ⟨J,v,?_,hv,hzero,?_⟩
  · exact hJsize.trans (mul_le_mul_of_nonneg_right (le_max_left C A) (by positivity))
  · intro M hM hML
    have hM₀ : 0 ≤ M := (Nat.cast_nonneg (n+1)).trans hM
    let K := ⌈M/(c*Real.sqrt (n+1 : ℕ))⌉₊
    let L := ⌈Real.sqrt (4*(J : ℝ)*Real.log (4*(n+1 : ℕ)+4))⌉₊
    let cap : (Fin J ⊕ Fin n) → ℕ := Sum.elim (fun _ => K) (fun _ => L)
    have hsum : (∑ j, cap j) = J*K+n*L := by simp [cap,Fintype.sum_sum_type]
    have hsize := integer_transfer_reserve_size_bound (n+1) J (Nat.succ_pos n) C c M hC.le hc hM hML
      (by simpa only [Nat.cast_add,Nat.cast_one] using hJsize)
    change ((2*(J*K+n*L) : ℕ) : ℝ) ≤ A*M*Real.sqrt (n+1 : ℕ) at hsize
    refine ⟨cap,?_,?_⟩
    · rw [hsum]
      exact hsize.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C A) hM₀) (Real.sqrt_nonneg _))
    · intro u hu hubound
      obtain ⟨coeff,hcoeff,hrepr⟩ := hrep M hM₀ u hu hubound
      refine ⟨coeff,?_,hrepr⟩
      rintro (j|j)
      · exact hcoeff (Sum.inl j)
      · exact hcoeff (Sum.inr j)
end BinaryAdjacencyRank
