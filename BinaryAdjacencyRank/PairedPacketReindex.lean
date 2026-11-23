module
public import BinaryAdjacencyRank.RegisteredExtension
public import BinaryAdjacencyRank.FiniteConditionalPairLaw
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Two physical packets are one packet with twice as many independent
coordinates, with both block evaluations specified. -/
theorem exists_paired_packet_equiv (m : ℕ) (Ω : Type*) :
    ∃ e : ((Fin m → Ω) × (Fin m → Ω)) ≃ (Fin (m+m) → Ω),
      (∀ x y i, e (x,y) (Fin.castAdd m i) = x i) ∧
      (∀ x y i, e (x,y) (Fin.natAdd m i) = y i) := by
  let e := (Equiv.sumArrowEquivProdArrow (Fin m) (Fin m) Ω).symm.trans
    (Equiv.arrowCongr finSumFinEquiv (Equiv.refl Ω))
  refine ⟨e, ?_, ?_⟩
  · intro x y i
    change Sum.elim x y (finSumFinEquiv.symm (Fin.castAdd m i)) = x i
    rw [← finSumFinEquiv_apply_left, Equiv.symm_apply_apply]
    rfl
  · intro x y i
    change Sum.elim x y (finSumFinEquiv.symm (Fin.natAdd m i)) = y i
    rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
    rfl

/-- A scalar sum over the doubled packet splits into the two original
coefficient sums. -/
theorem sum_paired_packet_coordinates (m : ℕ) {A : Type*} [AddCommMonoid A]
    (f : Fin (m+m) → A) :
    (∑ j, f j) = (∑ i : Fin m, f (Fin.castAdd m i)) +
      ∑ i : Fin m, f (Fin.natAdd m i) := by
  exact Fin.sum_univ_add f

/-- Independent physical weights factor exactly under any block-preserving
packet equivalence. -/
theorem paired_packet_product_weight (m : ℕ) {Ω : Type*}
    (e : ((Fin m → Ω) × (Fin m → Ω)) ≃ (Fin (m+m) → Ω))
    (hleft : ∀ x y i, e (x,y) (Fin.castAdd m i) = x i)
    (hright : ∀ x y i, e (x,y) (Fin.natAdd m i) = y i)
    (μ : Fin (m+m) → Ω → ℝ) (x y : Fin m → Ω) :
    (∏ j, μ j (e (x,y) j)) =
      (∏ i : Fin m, μ (Fin.castAdd m i) (x i))*
      (∏ i : Fin m, μ (Fin.natAdd m i) (y i)) := by
  rw [Fin.prod_univ_add]
  simp only [hleft,hright]

/-- The same block chart is linear for binary coefficient vectors. -/
theorem exists_paired_coefficient_equiv (m : ℕ) :
    ∃ e : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (m+m) → ZMod 2),
      (∀ x y i, e (x,y) (Fin.castAdd m i) = x i) ∧
      (∀ x y i, e (x,y) (Fin.natAdd m i) = y i) := by
  obtain ⟨e, hl, hr⟩ := exists_paired_packet_equiv m (ZMod 2)
  have heq (v w : Fin (m+m) → ZMod 2)
      (hl : ∀ i : Fin m, v (Fin.castAdd m i) = w (Fin.castAdd m i))
      (hr : ∀ i : Fin m, v (Fin.natAdd m i) = w (Fin.natAdd m i)) : v = w := by
    funext j
    obtain ⟨k,rfl⟩ := finSumFinEquiv.surjective j
    cases k with
    | inl i => exact hl i
    | inr i => exact hr i
  let E : ((Fin m → ZMod 2) × (Fin m → ZMod 2)) ≃ₗ[ZMod 2] (Fin (m+m) → ZMod 2) :=
    { e with
      map_add' := by
        rintro ⟨a₁,a₂⟩ ⟨b₁,b₂⟩
        change e (a₁+b₁,a₂+b₂) = e (a₁,a₂)+e (b₁,b₂)
        apply heq <;> intro i <;> simp only [hl,hr,Pi.add_apply,Prod.fst_add,Prod.snd_add]
      map_smul' := by
        rintro c ⟨a₁,a₂⟩
        change e (c • a₁,c • a₂) = c • e (a₁,a₂)
        apply heq <;> intro i <;> simp only [hl,hr,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd] }
  exact ⟨E,hl,hr⟩
end BinaryAdjacencyRank
