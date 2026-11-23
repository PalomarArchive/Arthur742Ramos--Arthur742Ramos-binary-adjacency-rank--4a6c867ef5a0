module
public import BinaryAdjacencyRank.ReferenceFourRecordTerminalFamily
public import BinaryAdjacencyRank.ProtectedSumsetEntropy
public import BinaryAdjacencyRank.GenericPacket
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The physical reference terminal family is built inside the positive
product support. Every retained packet therefore lies in every positional
physical bank, including when the ambient coordinate laws have zero atoms. -/
theorem exists_reference_supported_generic_terminal_packet_family (m H r : ℕ) {Ω E V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    [Fintype V] [AddCommGroup V] [Module (ZMod 2) V]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → (E × ZMod 2))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (D₀ : Submodule (ZMod 2) E) (S : Finset E) (C z n κ : ℝ)
    (hC : 0 ≤ C) (hr : 2 ≤ r) (hz : 0 < z)
    (hDdim : (Module.finrank (ZMod 2) D₀:ℝ) ≤ n)
    (hSpectrum : (S.card:ℝ) ≤ Real.exp (κ*z))
    (hentropy : (m:ℝ)*Real.log 2+n*Real.log 2+2*κ*z ≤ z/4)
    (hH : H ≤ 2*r) (hm : m ≤ r)
    (hdim : (Module.finrank (ZMod 2) V:ℝ) ≤ C*(r:ℝ)*Real.log (r:ℝ))
    (hscale : 10*Real.log (r:ℝ) ≤ (1/2:ℝ)*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if (f j x).1 = a then μ j x else 0) ≤ Real.exp (-(1/2:ℝ)*z))
    (adj : Fin H → Ω → Prop) (label : Ω → V)
    (parity : (Fin m → Ω) → Fin m → ZMod 2)
    (ν : (Fin m → Ω) → ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hν : ∀ ω, ν ω ≤ Λ*(∏ j, μ j (ω j))) :
    letI : DecidableEq (E × ZMod 2) := Classical.decEq _
    let A := Finset.univ.filter (fun ω : Fin m → Ω =>
      (0 < ∏ j, μ j (ω j)) ∧ (∀ c : Fin m → ZMod 2, c ≠ 0 →
      (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+S+S))
    let Rec := (Fin H → Fin (m+1)) × (Fin m → Fin (H+1)) × V × (Fin m → ZMod 2)
    let C₀ := 2*(C+5)
    ∃ rec : (Fin m → Ω) → Rec,
      (∀ y y', rec y = rec y' →
        (∀ i : Fin H, (Finset.univ.filter (fun j : Fin m => adj i (y j))).card =
          (Finset.univ.filter (fun j : Fin m => adj i (y' j))).card) ∧
        (∀ j : Fin m, (Finset.univ.filter (fun i : Fin H => adj i (y j))).card =
          (Finset.univ.filter (fun i : Fin H => adj i (y' j))).card) ∧
        (∑ j, label (y j)) = (∑ j, label (y' j)) ∧ parity y = parity y') ∧
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))) × Finset (Fin m → Ω))),
      (∑ ω, if ω ∉ A ∨ ω ∈ R (rec ω) then ν ω else 0) ≤ Λ*(Real.exp (-z/4)+2*Real.exp (-10*Real.log r)) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C₀+20)*r*Real.log r/((1/2:ℝ)*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-(1/2:ℝ)*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C₀+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  classical
  dsimp only
  let A := Finset.univ.filter (fun ω : Fin m → Ω =>
    (0 < ∏ j, μ j (ω j)) ∧ (∀ c : Fin m → ZMod 2, c ≠ 0 →
    (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+S+S))
  have hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1 := by
    have htotal : (∑ ω : Fin m → Ω, ∏ j, μ j (ω j)) = 1 := by
      rw [← Fintype.prod_sum]
      simp only [hmass,Finset.prod_const_one]
    apply le_trans ?_ htotal.le
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun ω _ _ =>
      Finset.prod_nonneg (fun j _ => hμ j (ω j)))
  have hforbidden := protected_double_sumset_exponential_card_bound D₀ S n κ z hDdim hSpectrum
  have hbad₀ := generic_packet_exception_exp_probability m μ hμ hmass (fun j x => (f j x).1)
    (n*Real.log 2+2*κ*z) (1/2) z hbound ((D₀:Set E).toFinset+S+S) hforbidden
    (by nlinarith only [hentropy])
  have hbad : (∑ ω, if ω ∉ A then ∏ j, μ j (ω j) else 0) ≤ Real.exp (-z/4) := by
    have heq : (-(1/2:ℝ)*z/2) = -z/4 := by ring
    rw [heq] at hbad₀
    have he (ω : Fin m → Ω) :
        (if ω ∉ A then ∏ j, μ j (ω j) else 0) =
        (if ¬(∀ c : Fin m → ZMod 2, c ≠ 0 →
          (∑ j, c j • (f j (ω j)).1) ∉ (D₀:Set E).toFinset+S+S)
        then ∏ j, μ j (ω j) else 0) := by
      by_cases hp : 0 < ∏ j, μ j (ω j)
      · simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,hp]
      · have hz : (∏ j, μ j (ω j)) = 0 :=
          le_antisymm (le_of_not_gt hp) (Finset.prod_nonneg (fun j _ => hμ j (ω j)))
        simp only [hz,ite_self]
    simp_rw [he]
    simpa only [not_forall,not_imp,not_not,exists_prop] using hbad₀
  have hbound' (j : Fin m) (a : E × ZMod 2) :
      (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-(1/2:ℝ)*z) := by
    have hh := finite_joint_atom_bound_of_component (μ j) (hμ j) (fun x => (f j x).1)
      (fun x => (f j x).2) _ (hbound j) a.1 a.2
    simpa only [Prod.mk.eta] using hh
  exact exists_reference_four_record_terminal_family m H r μ hμ hmass f F hF C (1/2) z hC hr
    (by norm_num) hz hH hm hdim hscale (by
      intro j a
      apply le_of_eq_of_le ?_ (hbound' j a)
      apply Finset.sum_congr rfl
      intro x _
      by_cases hf : f j x=a
      · rw [if_pos hf,if_pos hf]
      · rw [if_neg hf,if_neg hf]) adj label parity A hAmass ν Λ
    (Real.exp (-z/4)) hΛ hν hbad
end BinaryAdjacencyRank
