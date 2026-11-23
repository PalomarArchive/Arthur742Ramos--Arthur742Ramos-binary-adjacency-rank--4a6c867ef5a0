module
public import BinaryAdjacencyRank.IntegerTransferFrame
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- One fixed finite list of dense and sparse balanced directions has
bounded integer coefficients for every bounded zero-sum target. This is
the complete direction/capacity input to the physical graph assembly. -/
theorem exists_uniform_bounded_balanced_directions :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ n : ℕ, Even (n+1) →
      ∃ (J : ℕ) (v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ),
        n+1 ≤ J ∧ (J : ℝ) ≤ C*(n+1) ∧
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧
        (∀ j, ∑ i, v j i = 0) ∧
        ∀ M : ℝ, 0 ≤ M →
          let K := ⌈M/(c*Real.sqrt (n+1 : ℕ))⌉₊
          let H := ⌈Real.sqrt (4*(J : ℝ)*Real.log (4*(n+1 : ℕ)+4))⌉₊
          ∀ u : Fin (n+1) → ℤ, (∑ i, u i) = 0 → (∀ i, |(u i : ℝ)| ≤ M) →
            ∃ coeff : (Fin J ⊕ Fin n) → ℤ,
              (∀ j, |coeff j| ≤ (Sum.elim (fun _ : Fin J => K) (fun _ : Fin n => H) j : ℤ)) ∧
              ∀ i, u i = ∑ j, coeff j*v j i := by
  classical
  obtain ⟨C,c,hC,hc,hframe⟩ := exists_uniform_integer_transfer_frame
  refine ⟨C,c,hC,hc,?_⟩
  intro n hn
  obtain ⟨J,V,hJ,hJC,hV,hbalance,hrep⟩ := hframe (n+1) hn (Nat.succ_pos n)
  let sparse : Fin n → Fin (n+1) → ℤ := fun j => Pi.single j.castSucc 1-Pi.single (Fin.last n) 1
  let v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ := Sum.elim V sparse
  refine ⟨J,v,hJ,(by simpa only [Nat.cast_add,Nat.cast_one] using hJC),?_,?_,?_⟩
  · rintro (j|j) i
    · rcases hV j i with h|h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
    · change sparse j i = -1 ∨ sparse j i = 0 ∨ sparse j i = 1
      by_cases h₁ : j.castSucc = i <;> by_cases h₂ : Fin.last n = i <;>
        simp [sparse,Pi.single_apply,h₁,h₂]
  · rintro (j|j)
    · exact hbalance j
    · simp [v,sparse,Finset.sum_sub_distrib]
  · intro M hM
    dsimp only
    obtain ⟨_hcap,hrepr⟩ := hrep M hM
    intro u hu hbound
    obtain ⟨z,e,hz,hezero,he,hdecomp⟩ := hrepr u hu hbound
    refine ⟨Sum.elim z (fun j => e j.castSucc),?_,?_⟩
    · rintro (j|j)
      · exact_mod_cast hz j
      · exact_mod_cast he j.castSucc
    · intro i
      have herr := congrFun (zero_sum_transfer e hezero) i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at herr
      rw [Fintype.sum_sum_type]
      change u i = (∑ j : Fin J, z j*V j i)+∑ j : Fin n, e j.castSucc*sparse j i
      rw [← herr]
      exact hdecomp i
end BinaryAdjacencyRank
