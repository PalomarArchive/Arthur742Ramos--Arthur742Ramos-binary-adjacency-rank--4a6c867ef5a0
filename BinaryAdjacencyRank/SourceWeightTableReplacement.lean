module
public import BinaryAdjacencyRank.FiniteWeightTableIncidenceReplacement
public import BinaryAdjacencyRank.SourceIncidenceFourierBudget
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Source dimension, moment and entropy budgets yield simultaneous
physical replacement for every nonempty weight/table event. The Fourier
errors for single and paired candidates are computed on their actual spaces. -/
theorem source_terminal_weight_table_replacement (m q₀ : ℕ) {Ω I V Q R : Type*}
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
    (u a b c z H B M Z θ : ℝ)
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
    (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ (Real.exp (-(1/2:ℝ)*θ)))
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (d : ℝ) (hθ : 128 ≤ θ) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I) (hdimR : Module.finrank (ZMod 2) R ≤ m)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hMθ : M ≤ Real.exp (θ/16)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset (sumZeroRowSpace (I := I) (E := R)))
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ G x ω ∈ P b)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  have hθ₀ : 0 ≤ θ := by linarith only [hθ]
  have hdimR' : Module.finrank (ZMod 2) R ≤ 2*m := by omega
  have hdimR₂ : Module.finrank (ZMod 2) (R × R) ≤ 2*m := by
    rw [Module.finrank_prod]
    omega
  have hsingle := source_actual_incidence_fourier_budget (I := I) (R := R) (U := D.dualCoannihilator)
    m d θ M Z hθ hM hZ hell hdimR' hdimU hmθ hdθ hlogell hMθ
  have hpaired := source_actual_incidence_fourier_budget (I := I) (R := R × R) (U := D.dualCoannihilator)
    m d θ M Z hθ hM hZ hell hdimR₂ hdimU hmθ hdθ hlogell hMθ
  have hε : 0 ≤ Real.exp (-(1/8:ℝ)*θ) := (Real.exp_pos _).le
  have hε₁ : Real.exp (-(1/8:ℝ)*θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ₀])
  have hδ : 0 ≤ Real.exp (-(1/2:ℝ)*θ) := (Real.exp_pos _).le
  have hδ₁ : Real.exp (-(1/2:ℝ)*θ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hθ₀])
  have hεbound : Real.exp (-(1/8:ℝ)*θ) ≤ Real.exp (-θ/8) := le_of_eq (by congr 1; ring)
  exact finite_terminal_incidence_weight_table_replacement m q₀ D rowLabel v x₀ hx₀ μ hμ hmass f
    u a b c z H B (Real.exp (-(1/8:ℝ)*θ)) (Real.exp (-(1/2:ℝ)*θ)) M Z hε hε₁
    hbound F hF C S π hπ e T hT hflat hS hsmall hlarge ht hdecay hcz hcost hcut
    ν hνdef A hpairing G offset hG hδ hδ₁ hM hZdef hsmallfreq hmoment
    hsingle.1 hpaired.1 hsingle.2 hpaired.2 θ hθ hεbound hθz k P hentropy
end BinaryAdjacencyRank
