module
public import BinaryAdjacencyRank.TerminalLinearAtoms
public import BinaryAdjacencyRank.ConditionalExceptionalTail
public import BinaryAdjacencyRank.ExceptionalFirstTail
public import BinaryAdjacencyRank.ExponentialTailMoment
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The exceptional dimension of an actual terminal candidate has an
exponentially small weighted moment. The small tail uses terminal flatness;
the large tail uses independent physical pivots before class conditioning. -/
theorem terminal_exceptional_dimension_moment (m q₀ : ℕ) {Ω E Q : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B t : ℝ)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u * z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v, C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a * z) * (∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : (m : ℝ) * Real.log 2 + B + Real.log 2 ≤ (a - c) * z)
    (hlarge : (m : ℝ) * Real.log 2 + B ≤ (u - b) * z)
    (ht : 0 ≤ t) (hdecay : 1 ≤ b * z - t)
    (hcz : 8 ≤ c * z) (hcost : t * q₀ ≤ c * z / 4)
    (hcut : H - (b * z - t) * (q₀ + 1 : ℕ) ≤ -c * z) :
    let W := fun ω : Fin m → Ω => Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
    let ν := fun ω : Fin m → Ω =>
      if ω ∈ T then (∏ j, μ j (ω j)) / (∑ η ∈ T, ∏ j, μ j (η j)) else 0
    (∑ ω, if 0 < W ω then ν ω * Real.exp (t * W ω) else 0) ≤ Real.exp (-c * z / 2) := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  let ν : (Fin m → Ω) → ℝ := fun ω => if ω ∈ T then w ω / (∑ η ∈ T, w η) else 0
  let W : (Fin m → Ω) → ℕ := fun ω => Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2) (π '' {v : Fin m → ZMod 2 | F ω v ∈ S}))
  change (∑ ω, if 0 < W ω then ν ω * Real.exp (t * W ω) else 0) ≤ _
  have hw (ω : Fin m → Ω) : 0 ≤ w ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hTpos : 0 < ∑ ω ∈ T, w ω := (Real.exp_pos _).trans_le hT
  obtain ⟨hν, hνmass⟩ := terminal_candidate_law w hw T hTpos
  have hN : (Fintype.card (Fin m → ZMod 2) : ℝ) ≤ Real.exp ((m : ℝ) * Real.log 2) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
      Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), le_refl]
  have hanti (v : Fin m → ZMod 2) (hv : π v ≠ 0) (e : E) :
      (∑ ω, if F ω v = e then ν ω else 0) ≤ 2 * Real.exp (-a * z) := by
    exact terminal_linear_atom_bound w T (fun ω v => F ω v) C
      {v | π v = 0} (Real.exp (-a * z)) hTpos (by
        intro v hv e d
        exact hflat v hv e d) v hv e
  have hpositive : (∑ ω, if 0 < W ω then ν ω else 0) ≤ Real.exp (-c * z) :=
    exceptional_positive_dimension_exponential_bound ν hν F π S
      ((m : ℝ) * Real.log 2) B a c z hanti hN hS hsmall
  have htail (q : ℕ) (_hq : q₀ < q) :
      (∑ ω, if q ≤ W ω then ν ω else 0) ≤ Real.exp (H - (b * z) * q) := by
    change (∑ ω, if q ≤ W ω then
      (if ω ∈ T then w ω / (∑ η ∈ T, w η) else 0) else 0) ≤ _
    rw [terminal_candidate_event]
    exact conditional_exceptional_span_tail m q μ hμ hmass f B u b z H hbound F hF S π hS hlarge T hT
  exact exceptional_exponential_moment_bound ν W hν (Module.finrank (ZMod 2) Q) q₀
    (fun ω => Submodule.finrank_le _) t H (b*z) c z ht hdecay hcz hcost hcut hpositive htail
end BinaryAdjacencyRank
