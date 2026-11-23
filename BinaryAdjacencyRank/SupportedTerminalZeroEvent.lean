module
public import BinaryAdjacencyRank.PairedTerminalExceptionalTails
public import BinaryAdjacencyRank.SupportedCandidateDimensionTails
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

set_option backward.isDefEq.respectTransparency false in
/-- For an actual terminal class of independent physical packet coordinates,
flat unregistered affine forms, the pivot budget, and physical atom estimates
imply the uniform rare-event conclusion. Both exceptional tails are derived
from the physical class rather than assumed as separate hypotheses. -/
theorem supported_terminal_physical_candidate_zero_event (m ell q₀ : ℕ) {Ω E Q R A : Type*}
    [Fintype Ω] [Fintype E] [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [Fintype R] [DecidableEq R] [Fintype A] [Nonempty A]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (u a b c z H B ε : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω v, F ω v = ∑ j, v j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset E) (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ v, π v ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω v,C ω v) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (S.card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z) (hcost : (((ell-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((ell-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (W : (Fin m → Ω) → ℕ)
    (hW : ∀ ω, W ω = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (π '' {v | F ω v ∈ S})))
    (W₂ : (Fin m → Ω) → (Fin m → Ω) → ℕ)
    (hW₂ : ∀ x y, W₂ x y = Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((π.prodMap π) ''
        {vw : (Fin m → ZMod 2) × (Fin m → ZMod 2) | F x vw.1+F y vw.2 ∈ S})))
    (rowBank : Finset R) (hrowBank : rowBank.Nonempty) (G : R → (Fin m → Ω) → A)
    (hsingle : ∀ ω, 0 < ν ω → W ω = 0 → ∀ x,
      (1-ε)/(Fintype.card A : ℝ) ≤ ((rowBank.filter (fun ρ => G ρ ω = x)).card : ℝ)/rowBank.card)
    (hpair : ∀ ω η, 0 < ν ω → 0 < ν η → ∀ x y,
      ((rowBank.filter (fun ρ => G ρ ω = x ∧ G ρ η = y)).card : ℝ)/rowBank.card ≤
        (1+ε)*(2 : ℝ)^(W₂ ω η*(ell-1))/(Fintype.card A : ℝ)^2)
    (P : Finset A) (hP : P.Nonempty) :
    ((rowBank.filter (fun ρ => ¬∃ ω, 0 < ν ω ∧ G ρ ω ∈ P)).card : ℝ)/rowBank.card ≤
      3*(ε+Real.exp (-c*z/2)+ε*Real.exp (-c*z/2)) := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  have hw (ω : Fin m → Ω) : 0 ≤ w ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hTpos : 0 < ∑ ω ∈ T, w ω := (Real.exp_pos _).trans_le hT
  obtain ⟨hν,hνmass⟩ : (∀ ω, 0 ≤ ν ω) ∧ (∑ ω, ν ω = 1) := by
    simpa only [hνdef] using terminal_candidate_law w hw T hTpos
  have hanti (v : Fin m → ZMod 2) (hv : π v ≠ 0) (e : E) :
      (∑ ω, if F ω v = e then ν ω else 0) ≤ 2*Real.exp (-a*z) := by
    simpa only [hνdef] using terminal_linear_atom_bound w T
      (fun ω v => F ω v) C {v | π v = 0} (Real.exp (-a*z)) hTpos hflat v hv e
  have hN : (Fintype.card (Fin m → ZMod 2) : ℝ) ≤ Real.exp ((m : ℝ)*Real.log 2) := by
    simp only [Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 2),le_refl]
  have hsmall' : (m : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z := by
    have hm0 : 0 ≤ (m : ℝ)*Real.log 2 := mul_nonneg (Nat.cast_nonneg m) (Real.log_nonneg (by norm_num))
    push_cast at hsmall
    nlinarith only [hsmall,hm0]
  have hpositive : (∑ ω, if 0 < W ω then ν ω else 0) ≤ Real.exp (-c*z) := by
    simpa only [← hW] using exceptional_positive_dimension_exponential_bound ν hν F π S
      ((m : ℝ)*Real.log 2) B a c z hanti hN hS hsmall'
  obtain ⟨hpositive₂,htail₂⟩ := paired_terminal_exceptional_dimension_tails m μ hμ hmass f u a b c z H B
    hbound F hF C S π T hT hflat hS hsmall hlarge ν hνdef W₂ hW₂
  exact supported_candidate_zero_event_of_dimension_tails rowBank hrowBank ν hν hνmass G W W₂ ell
    (Module.finrank (ZMod 2) (Q × Q)) q₀ ε (2*H) (b*z) c z hε hε₁
    (fun x y => by rw [hW₂]; exact Submodule.finrank_le _)
    ht hdecay hcz hcost hcut hpositive hpositive₂ (fun q _ => htail₂ q) hsingle hpair P hP
end BinaryAdjacencyRank
