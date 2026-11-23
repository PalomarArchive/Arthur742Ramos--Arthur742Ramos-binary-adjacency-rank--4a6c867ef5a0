module
public import BinaryAdjacencyRank.SourceWeightTableReplacement
public import BinaryAdjacencyRank.TerminalPhysicalIncidenceChart
public import BinaryAdjacencyRank.TerminalPhysicalSupport
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- Simultaneous weight/table replacement stated directly for the actual
physical incidence matrices. The nominal quotient, affine chart, all
candidate-specific offsets and Fourier error terms are constructed internally. -/
theorem physical_terminal_weight_table_replacement (m q₀ : ℕ) {Ω I V : Type*}
    [Fintype Ω] [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (e : (Fin m → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (Fin m → ZMod 2))
    (he : ∀ a x, e a x = ∑ j, a j*x j)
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
    (T : Finset (Fin m → Ω))
    (hT : Real.exp (-H) ≤ ∑ ω ∈ T, ∏ j, μ j (ω j))
    (hflat : ∀ w, w ∉ K → ∀ e d,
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
    (ref : I → Fin m → ZMod 2)
    (Mat : (∀ i, X i) → (Fin m → Ω) → I → Fin m → ZMod 2)
    (const : (Fin m → Ω) → I → Fin m → ZMod 2)
    (hphysical : ∀ x ω i j, Mat x ω i j = f j (ω j) (rowLabel i (x i)).val+const ω i j)
    (hcommon : ∀ x, (∑ i, rowLabel i (x i)) = v → ∀ ω ∈ T,
      (∑ i, Mat x ω i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ j, a j*Mat x ω i j) = ∑ j, a j*ref i j)
    (hregistered : ∀ ω ∈ T, ∀ a ∈ K, (∑ j, a j • f j (ω j)) ∈ D)
    (hM : 0 ≤ M)
    (hZdef : Z = (Fintype.card D.dualCoannihilator : ℝ)*
      (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card /
        Fintype.card (∀ i, X i))
    (hsmallfreq : ∀ i ξ, ξ ∉ S.image D.dualCoannihilator.dualRestrict →
      |binaryFourier (rowLabel i) Finset.univ ξ| ≤ (Real.exp (-(1/2:ℝ)*θ)))
    (hmoment : ∀ i, (∑ ξ : Module.Dual (ZMod 2) D.dualCoannihilator,
      |binaryFourier (rowLabel i) Finset.univ ξ|^(Fintype.card I-Fintype.card I/2)) ≤ M)
    (d : ℝ) (hθ : 128 ≤ θ) (hZ : 1/2 ≤ Z)
    (hell : 4 ≤ Fintype.card I)
    (hdimU : (Module.finrank (ZMod 2) D.dualCoannihilator : ℝ) ≤ d)
    (hmθ : (m : ℝ) ≤ θ/64) (hdθ : d ≤ θ*Fintype.card I/64)
    (hlogell : Real.log (Fintype.card I : ℝ) ≤ θ/32) (hMθ : M ≤ Real.exp (θ/16)) (hθz : θ ≤ 4*c*z)
    (k : ℕ)
    (P : ((I → Fin (m+1)) × (I → Fin k → ZMod 2)) →
      Finset {N : I → Fin m → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
        ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j})
    (hentropy : (Fintype.card I : ℝ)*Real.log (m+1 : ℕ)+
      ((Fintype.card I*k : ℕ):ℝ)*Real.log 2 ≤ θ/32) :
    ((Finset.univ.filter (fun x : (∀ i, X i) => (∑ i, rowLabel i (x i)) = v ∧
      ∃ b, (P b).Nonempty ∧ ¬∃ ω, 0 < ν ω ∧ ∃ N ∈ P b, N.val = Mat x ω)).card : ℝ)/
        (Finset.univ.filter (fun x : (∀ i, X i) => ∑ i, rowLabel i (x i) = v)).card ≤
      Real.exp (-θ/32) := by
  classical
  let R := (K.map e.toLinearMap).dualCoannihilator
  letI : Finite (Module.Dual (ZMod 2) R) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) R) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) (R × R)) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) (R × R)) := Fintype.ofFinite _
  letI : Fintype (sumZeroRowSpace (I := I) (E := R)) := Fintype.ofFinite _
  letI : Fintype (sumZeroRowSpace (I := I) (E := R × R)) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R))) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R))) := Fintype.ofFinite _
  letI : Finite (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R))) := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := R × R))) := Fintype.ofFinite _
  have hsupport (ω : Fin m → Ω) (hω : 0 < ν ω) : ω ∈ T :=
    (positive_terminal_candidate_support m μ hμ T ν hνdef ω hω).1
  obtain ⟨chart,q,A,G,offset,hchart,hq,hA,hpairing,hG,hdecode⟩ :=
    exists_terminal_physical_incidence_chart K e he D T ν hsupport
      (fun ω j => f j (ω j)) F hF hregistered rowLabel v x₀ hx₀ Mat const hphysical ref hcommon
  let Pnom := fun b => (P b).image chart
  have hdimR : Module.finrank (ZMod 2) R ≤ m := by
    have hh := Submodule.finrank_le R
    simpa only [Module.finrank_pi_fintype,Module.finrank_self,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul,mul_one] using hh
  have hflat' : ∀ w, K.mkQ w ≠ 0 → ∀ e d,
      (∑ ω ∈ T, if (F ω w,C ω w) = (e,d) then ∏ j, μ j (ω j) else 0) ≤
        Real.exp (-a*z)*(∑ ω ∈ T, ∏ j, μ j (ω j)) := by
    intro w hw
    apply hflat w
    intro hwK
    exact hw ((Submodule.Quotient.mk_eq_zero K).mpr hwK)
  have hh := source_terminal_weight_table_replacement m q₀ D rowLabel v x₀ hx₀ μ hμ hmass f
    u a b c z H B M Z θ hbound F hF C S K.mkQ K.mkQ_surjective q T hT hflat'
    hS hsmall hlarge ht hdecay hcz hcost hcut ν hνdef A hpairing G offset
    (fun ω hω x hx => hG ω hω x (Finset.mem_filter.mp hx).2)
    hM hZdef hsmallfreq hmoment d hθ hZ hell hdimR hdimU hmθ hdθ hlogell hMθ hθz k Pnom hentropy
  have hrealize (x : ∀ i, X i) (hx : (∑ i, rowLabel i (x i)) = v) (b) :
      (∃ ω, 0 < ν ω ∧ G x ω ∈ Pnom b) ↔
        ∃ ω, 0 < ν ω ∧ ∃ N ∈ P b, N.val = Mat x ω := by
    constructor
    · rintro ⟨ω,hω,hmem⟩
      obtain ⟨N,hN,hNeq⟩ := Finset.mem_image.mp hmem
      refine ⟨ω,hω,N,hN,?_⟩
      have hh' := congrArg (fun y => (chart.symm y).val) hNeq
      simpa only [Equiv.symm_apply_apply,hdecode ω hω x hx] using hh'
    · rintro ⟨ω,hω,N,hN,hNval⟩
      refine ⟨ω,hω,Finset.mem_image.mpr ⟨N,hN,?_⟩⟩
      have hNeq : N = chart.symm (G x ω) := Subtype.ext (hNval.trans (hdecode ω hω x hx).symm)
      rw [hNeq,Equiv.apply_symm_apply]
  convert hh using 1 <;> congr 3 <;> ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  by_cases hx : (∑ i, rowLabel i (x i)) = v
  · simp only [hx,true_and]
    apply exists_congr
    intro b
    rw [hrealize x hx b]
    simp only [Pnom,Finset.image_nonempty]
  · simp only [hx,false_and]
end BinaryAdjacencyRank
