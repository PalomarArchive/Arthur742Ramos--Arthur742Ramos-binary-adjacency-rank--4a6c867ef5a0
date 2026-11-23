module
public import BinaryAdjacencyRank.FiniteExponentialReplacement
public import BinaryAdjacencyRank.UniformWeightTableReplacement
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- The actual finite physical incidence theorem simultaneously realizes
all nonempty weight/frozen-table events, allowing their selection after the
ordinary rows are observed. Candidate-specific affine offsets are retained. -/
theorem finite_terminal_incidence_weight_table_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    [AddCommGroup Q] [Module (ZMod 2) Q] [Module.Finite (ZMod 2) Q]
    [AddCommGroup R] [Module (ZMod 2) R] [Module.Finite (ZMod 2) R]
    [Fintype (Module.Dual (ZMod 2) R)] [Fintype (Module.Dual (ZMod 2) (R × R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R))]
    [Fintype (sumZeroRowSpace (I := I) (E := R × R))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R)))]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R)))]
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V))
    [Fintype D.dualCoannihilator] [Fintype (Module.Dual (ZMod 2) D.dualCoannihilator)]
    {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (rowLabel : ∀ i, X i → D.dualCoannihilator) (v : D.dualCoannihilator)
    (x₀ : ∀ i, X i) (hx₀ : (∑ i, rowLabel i (x₀ i)) = v)
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1)
    (f : Fin m → Ω → Module.Dual (ZMod 2) V)
    (u a b c z H B ε δ M Z : ℝ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hbound : ∀ j e, (∑ x : Ω, if f j x = e then μ j x else 0) ≤ Real.exp (-u*z))
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] Module.Dual (ZMod 2) V)
    (hF : ∀ ω w, F ω w = ∑ j, w j • f j (ω j))
    (C : (Fin m → Ω) → (Fin m → ZMod 2) → ZMod 2)
    (S : Finset (Module.Dual (ZMod 2) V))
    (π : (Fin m → ZMod 2) →ₗ[ZMod 2] Q) (hπ : Function.Surjective π)
    (e : Q ≃ₗ[ZMod 2] Module.Dual (ZMod 2) R)
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, π w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)))
    (hS : (((D : Set (Module.Dual (ZMod 2) V)).toFinset+S+S).card : ℝ) ≤ Real.exp B)
    (hsmall : ((m+m : ℕ) : ℝ)*Real.log 2+B+Real.log 2 ≤ (a-c)*z)
    (hlarge : ((m+m : ℕ) : ℝ)*Real.log 2+B ≤ (u-b)*z)
    (ht : 0 ≤ ((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hdecay : 1 ≤ b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)
    (hcz : 8 ≤ c*z)
    (hcost : (((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*q₀ ≤ c*z/4)
    (hcut : 2*H-(b*z-((Fintype.card I-1 : ℕ) : ℝ)*Real.log 2)*(q₀+1 : ℕ) ≤ -c*z)
    (ν : (Fin m → Ω) → ℝ)
    (hνdef : ∀ ω, ν ω = if ω ∈ T then
      (∏ j, μ j (ω j))/(∑ η ∈ T, ∏ j, μ j (η j)) else 0)
    (A : (Fin m → Ω) → D.dualCoannihilator →ₗ[ZMod 2] R)
    (hpairing : ∀ ω, 0 < ν ω → ∀ w x, e (π w) (A ω x) = F ω w x.val)
    (G : (∀ i, X i) → (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (offset : (Fin m → Ω) → sumZeroRowSpace (I := I) (E := R))
    (hG : ∀ ω, 0 < ν ω →
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v),
      ∀ i, (G x ω).val i = A ω (rowLabel i (x i)-rowLabel i (x₀ i))+(offset ω).val i)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ δ)
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (hrowSmall : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) R*δ) ≤ 1/2)
    (hrowSmall₂ : (Fintype.card I : ℝ)*((2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ) ≤ 1/2)
    (hbudget : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) R*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (hbudget₂ : 2*(M/Z)*Fintype.card I*(2 : ℝ)^Module.finrank (ZMod 2) (R × R)*δ+
      Fintype.card (sumZeroRowSpace (I := I) (E := R × R))*
        ((Fintype.card (Module.Dual (ZMod 2) D.dualCoannihilator) : ℝ)*δ^(Fintype.card I-Fintype.card I/2)/Z) ≤ ε)
    (θ : ℝ) (hθ : 128 ≤ θ) (hεbound : ε ≤ Real.exp (-θ/8)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset (sumZeroRowSpace (I := I) (E := R)))
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P b)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  classical
  let Srow := Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)
  have hfamily := uniform_weight_table_replacement_bound m Srow ν G P θ
    (by simpa only [Fintype.card_fin] using hentropy) (by
      intro β hβ
      have hh := finite_terminal_incidence_replacement_exponential m q₀ D rowLabel v x₀ hx₀ μ hμ hmass f
        u a b c z H B ε δ M Z hε hε₁ hbound F hF C S π hπ e T hT hflat hS hsmall hlarge
        ht hdecay hcz hcost hcut ν hνdef A hpairing G offset hG hδ hδ₁ hM hZdef hsmallfreq hmoment
        hrowSmall hrowSmall₂ hbudget hbudget₂ θ hθ hεbound hθz (P β) hβ
      convert hh using 1 <;> congr 3 <;> ext x <;>
        simp only [Srow,Finset.mem_filter,Finset.mem_univ,true_and])
  convert hfamily using 1 <;> congr 3 <;> ext x <;>
    simp only [Srow,Finset.mem_filter,Finset.mem_univ,true_and]

end BinaryAdjacencyRank
