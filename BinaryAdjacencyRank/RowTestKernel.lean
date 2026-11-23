module

public import BinaryAdjacencyRank.CountingFourier

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A test on independent rows annihilates every sum-zero row variation
exactly when it is a common test on all rows. This is the diagonal relation
in the character quotient used in Lemma 5. -/
theorem row_test_annihilates_sum_zero_iff {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] (T : I → Module.Dual (ZMod 2) E) :
    (∀ M : I → E, (∑ i, M i) = 0 → (∑ i, T i (M i)) = 0) ↔ ∀ i j, T i = T j := by
  constructor
  · intro h i j
    apply LinearMap.ext
    intro x
    let M := (Pi.single i x : I → E) - Pi.single j x
    have hsum : (∑ k, M k) = 0 := by simp [M, Finset.sum_sub_distrib]
    have htest (a : I) : (∑ k, T k ((Pi.single a x : I → E) k)) = T a x := by
      simp [Pi.single_apply, apply_ite]
    have hh := h M hsum
    simp only [M, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, htest] at hh
    exact sub_eq_zero.mp hh
  · intro h M hsum
    let i₀ : I := Classical.arbitrary I
    calc
      _ = ∑ i, T i₀ (M i) := Finset.sum_congr rfl (fun i _ => by rw [h i i₀])
      _ = T i₀ (∑ i, M i) := (map_sum (T i₀) M Finset.univ).symm
      _ = 0 := by rw [hsum, map_zero]

end BinaryAdjacencyRank
