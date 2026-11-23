module
public import BinaryAdjacencyRank.LinearPivotEquations
public import BinaryAdjacencyRank.PivotColumns
public import Mathlib.Logic.Equiv.Sum
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Every independent family of prescribed affine combinations in a
physical independent packet costs one atom bound for each independent row. -/
theorem joint_binary_linear_equations_probability (s m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (p : ℝ) (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ p)
    (M : Matrix (Fin s) (Fin m) (ZMod 2)) (hrows : LinearIndependent (ZMod 2) M.row)
    (target : Fin s → E) :
    (∑ ω : Fin m → Ω, if (∀ k, (∑ j, M k j • f j (ω j)) = target k)
      then ∏ j, μ j (ω j) else 0) ≤ p ^ s := by
  classical
  obtain ⟨ι, N, hι, hNM⟩ := exists_binary_pivot_columns s m M hrows
  let Q := {j : Fin m // j ∉ Set.range ι}
  let e : (Fin s ⊕ Q) ≃ Fin m :=
    (Equiv.sumCongr (Equiv.ofInjective ι hι) (Equiv.refl Q)).trans (Equiv.sumCompl (Set.range ι))
  have heleft (i : Fin s) : e (Sum.inl i) = ι i := rfl
  have heright (j : Q) : e (Sum.inr j) = j.val := rfl
  let μP : Fin s → Ω → ℝ := fun i => μ (ι i)
  let μQ : Q → Ω → ℝ := fun j => μ j.val
  let fP : Fin s → Ω → E := fun i => f (ι i)
  let T : (Q → Ω) → Fin s → E := fun η k => target k - ∑ j : Q, M k j.val • f j.val (η j)
  have hb := independent_linear_pivot_equations_bound μP μQ
    (fun i x => hμ (ι i) x) (fun j x => hμ j.val x) (fun j => hmass j.val)
    fP (fun _ => p) (fun i a => hbound (ι i) a)
    (fun k i => M k (ι i)) N hNM T
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  let q : ((Fin s ⊕ Q) → Ω) → (Fin m → Ω) := fun ω => ω ∘ e.symm
  let a : ((Fin m → Ω) ≃ ((Fin s ⊕ Q) → Ω)) := Equiv.arrowCongr e.symm (Equiv.refl Ω)
  have ha (ω : (Fin s ⊕ Q) → Ω) : a.symm ω = q ω := rfl
  rw [← a.symm.sum_comp (fun ω : Fin m → Ω =>
    if (∀ k, (∑ j, M k j • f j (ω j)) = target k) then ∏ j, μ j (ω j) else 0)]
  convert hb using 1
  apply Finset.sum_congr rfl
  intro ω _
  have hq (j : Fin s ⊕ Q) : q ω (e j) = ω j := by
    change ω (e.symm (e j)) = ω j
    rw [e.symm_apply_apply]
  have hsum (k : Fin s) : (∑ j : Fin m, M k j • f j (q ω j)) =
      (∑ i : Fin s, M k (ι i) • f (ι i) (ω (Sum.inl i))) +
      ∑ j : Q, M k j.val • f j.val (ω (Sum.inr j)) := by
    rw [← e.sum_comp (fun j => M k j • f j (q ω j)), Fintype.sum_sum_type]
    simp only [hq]
    simp only [heleft, heright]
  have htest : (∀ k, (∑ j : Fin m, M k j • f j (q ω j)) = target k) ↔
      ∀ k, (∑ j : Fin s, M k (ι j) • fP j (ω (Sum.inl j))) = T (fun j => ω (Sum.inr j)) k := by
    simp only [hsum, T, fP, eq_sub_iff_add_eq]
  have hprod : (∏ j : Fin m, μ j (q ω j)) =
      ∏ j : Fin s ⊕ Q, Sum.elim μP μQ j (ω j) := by
    rw [← e.prod_comp (fun j => μ j (q ω j))]
    apply Finset.prod_congr rfl
    intro j _
    rw [hq]
    rcases j with j | j <;> rfl
  simp only [ha, htest, hprod]
  split_ifs <;> rfl
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- Independent affine constraints give the exponential joint-pivot cost
used in the depth estimate, with no replacement of physical tuples by labels. -/
theorem joint_binary_linear_equations_exp_probability (s m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u z : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (M : Matrix (Fin s) (Fin m) (ZMod 2)) (hrows : LinearIndependent (ZMod 2) M.row)
    (target : Fin s → E) :
    (∑ ω : Fin m → Ω, if (∀ k, (∑ j, M k j • f j (ω j)) = target k)
      then ∏ j, μ j (ω j) else 0) ≤ Real.exp (-u * z * s) := by
  have hh := joint_binary_linear_equations_probability s m μ hμ hmass f (Real.exp (-u * z)) hbound M hrows target
  have heq : Real.exp (-u * z) ^ s = Real.exp (-u * z * s) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  exact hh.trans_eq heq
end BinaryAdjacencyRank
