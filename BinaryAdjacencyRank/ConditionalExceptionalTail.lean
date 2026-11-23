module
public import BinaryAdjacencyRank.IndependentForbiddenForms
public import BinaryAdjacencyRank.ConditionalEventMass
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The candidate-specific exceptional-dimension tail, including the
actual cost of conditioning the physical packet on a terminal class. -/
theorem conditional_exceptional_span_tail (m q : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (A u c z H : ℝ)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j)) (S : Finset E)
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (hS : (S.card : ℝ) ≤ Real.exp A)
    (hbudget : (m : ℝ) * Real.log 2 + A ≤ (u - c) * z)
    (T : Finset (Fin m → Ω)) (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    [DecidablePred (fun ω : Fin m → Ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S})))] :
    (∑ ω ∈ T, if q ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
      then ∏ j, μ j (ω j) else 0) / (∑ ω ∈ T, ∏ j, μ j (ω j)) ≤
        Real.exp (H - c * z * q) := by
  classical
  have hb := exceptional_quotient_span_mass_bound m q μ hμ hmass f (Real.exp (-u * z))
    (Real.exp_pos _).le hbound F hF S π
  have hp := hb.trans (forbidden_witness_exponential_budget m q S.card A u c z hS hbudget)
  have hh := finite_conditional_exponential_tail (fun ω : Fin m → Ω => ∏ j, μ j (ω j))
    (fun ω => Finset.prod_nonneg (fun j _ => hμ j (ω j))) T
    (fun ω => q ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))) H (c * z * q) hT (by simpa only [neg_mul] using hp)
  exact hh
end BinaryAdjacencyRank
