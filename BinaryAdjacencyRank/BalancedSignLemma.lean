module

public import BinaryAdjacencyRank.BalancedSignFamily

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Lemma 6 of the manuscript, with uniform absolute constants and an
explicit linear family-size bound on every positive even dimension. -/
theorem exists_balanced_sign_family :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℕ, Even t → 0 < t →
      ∃ (J : ℕ) (v : Fin J → Fin t → ℝ),
        0 < J ∧ (J : ℝ) ≤ C * t ∧
        (∀ j i, v j i = 1 ∨ v j i = -1) ∧ (∀ j, (∑ i, v j i) = 0) ∧
        ∀ y : Fin t → ℝ, (∑ i, y i) = 0 →
          c * J * Real.sqrt (∑ i, y i ^ 2) ≤ ∑ j, |∑ i, v j i * y i| := by
  classical
  obtain ⟨C, hC, hfamily⟩ := exists_linear_size_balanced_sign_family
  refine ⟨C, 1 / 768, hC, by norm_num, ?_⟩
  intro t ht htpos
  obtain ⟨n, htn⟩ := ht
  have hn : 0 < n := by omega
  have htn' : 2 * n = t := by omega
  obtain ⟨J, v, hJ, hJsize, hsign, hbalance, hlower⟩ := hfamily n hn
  let I := Fin n × ZMod 2
  let e : Fin t ≃ I := Fintype.equivOfCardEq (by
    simp only [I, Fintype.card_fin, Fintype.card_prod, ZMod.card]
    omega)
  let V : Fin J → Fin t → ℝ := fun j i => v j (e i)
  refine ⟨J, V, hJ, (by simpa only [htn'] using hJsize),
    (fun j i => hsign j (e i)), ?_, ?_⟩
  · intro j
    change (∑ i : Fin t, v j (e i)) = 0
    rw [Equiv.sum_comp e (v j)]
    exact hbalance j
  · intro y hy
    let z : I → ℝ := fun a => y (e.symm a)
    have hz : (∑ a : I, z a) = 0 := by
      rw [Equiv.sum_comp e.symm y]
      exact hy
    have henergy : (∑ a : I, z a ^ 2) = ∑ i : Fin t, y i ^ 2 :=
      Equiv.sum_comp e.symm (fun i => y i ^ 2)
    have hinner (j : Fin J) : (∑ i : Fin t, V j i * y i) = ∑ a : I, v j a * z a := by
      have hh := Equiv.sum_comp e (fun a => v j a * z a)
      simpa only [V, z, Equiv.symm_apply_apply] using hh
    have hout := hlower z hz
    rw [henergy] at hout
    exact hout.trans_eq (Finset.sum_congr rfl (fun j hj => congrArg (fun a : ℝ => |a|) (hinner j).symm))

end BinaryAdjacencyRank
