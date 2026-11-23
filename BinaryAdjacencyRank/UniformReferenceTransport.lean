module
public import BinaryAdjacencyRank.FiniteConditionalTransport
public import BinaryAdjacencyRank.PhysicalReferenceMarginal
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The exposed marginal of one conditioned uniform configuration law is
exactly its normalized completion likelihood after any coordinate split. -/
theorem uniform_conditioned_equiv_product_marginal {C A Y : Type*}
    [Fintype C] [Fintype A] [Fintype Y] [Nonempty A] [Nonempty Y]
    (e : C ≃ A × Y) (P : C → Prop) (Q : (A × Y) → Prop)
    (hP : ∀ x, P x ↔ Q (e x)) (a : A) :
    (∑ x : C, if (e x).1=a then
      (if P x then 1/((Finset.univ.filter P).card:ℝ) else 0) else 0) =
      (∑ y : Y, if Q (a,y) then (1/(Fintype.card A:ℝ))*(1/(Fintype.card Y:ℝ)) else 0)/
      (∑ p : A × Y, if Q p then (1/(Fintype.card A:ℝ))*(1/(Fintype.card Y:ℝ)) else 0) := by
  classical
  rw [uniform_conditioned_equiv_marginal e P Q hP a]
  rw [← Finset.sum_filter,← Finset.sum_filter,Finset.sum_const,Finset.sum_const]
  simp only [nsmul_eq_mul]
  exact (mul_div_mul_right _ _ (show (1/(Fintype.card A:ℝ))*(1/(Fintype.card Y:ℝ)) ≠ 0 by positivity)).symm

/-- Every moment-controlled physical block is an exposed marginal of the
same actual uniform zero-sum reference law. Arbitrary equivalent coordinate
splits introduce no additional density error. -/
theorem physical_reference_global_exposed_marginal {C Ω I J W E : Type*}
    [Fintype C] [Fintype Ω] [Nonempty Ω] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    [AddCommGroup E] [Module (ZMod 2) E]
    (j : W →ₗ[ZMod 2] E) (hj : Function.Injective j)
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (e : C ≃ Ω × (∀ i, X i)) (total : C → E)
    (raw : ∀ i, X i → E) (base : I ⊕ J → E) (reserve : E)
    (row : ∀ i, X i → W) (hrow : ∀ i x, j (row i x)=raw i x-base i)
    (exposed : Ω → E) (exposedBase : E) (shift : Ω → W)
    (htotal : ∀ c, total c=(∑ i, raw i ((e c).2 i))+exposed (e c).1+reserve)
    (hshift : ∀ ω, j (shift ω)=exposed ω-exposedBase)
    (w : W) (hw : j w=(∑ i, base i)+exposedBase+reserve)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ i : I, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X (.inl i), binarySign (φ (row (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ i : J, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X (.inr i), binarySign (φ (row (.inr i) x))) / Fintype.card (X (.inr i))| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    (Finset.univ.filter (fun c => total c=0)).Nonempty ∧
    let ν := fun c : C => if total c=0 then
      1/((Finset.univ.filter (fun c => total c=0)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω,
      (1-4*ε)*(1/(Fintype.card Ω:ℝ)) ≤ (∑ c, if (e c).1=ω then ν c else 0) ∧
      (∑ c, if (e c).1=ω then ν c else 0) ≤ (1+4*ε)*(1/(Fintype.card Ω:ℝ)) := by
  classical
  let P : C → Prop := fun c => total c=0
  let Q : Ω × (∀ i, X i) → Prop := fun p => (∑ i, raw i (p.2 i))+exposed p.1+reserve=0
  have hP (c : C) : P c ↔ Q (e c) := by dsimp only [P,Q]; rw [htotal]
  let μ : Ω → ℝ := fun _ => 1/(Fintype.card Ω:ℝ)
  have hμ (ω : Ω) : 0 ≤ μ ω := by dsimp only [μ]; positivity
  have hmass : ∑ ω, μ ω=1 := by simp [μ,div_eq_mul_inv]
  obtain ⟨hZ,hν,hνmass,hpoint⟩ := physical_reference_conditioned_marginal j hj μ hμ hmass
    raw base reserve row hrow exposed exposedBase shift hshift w hw E₀ g ε hε hεhalf hmoment hgap hmix
  have hQcard : (Finset.univ.filter Q).card ≠ 0 := by
    intro h
    have heq : (∑ p : Ω × (∀ i, X i), if Q p then
        (1/(Fintype.card Ω:ℝ))*(1/(Fintype.card (∀ i, X i):ℝ)) else 0)=0 := by
      rw [← Finset.sum_filter,Finset.sum_const,h]
      simp
    exact (ne_of_gt hZ) heq
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hQcard)
  have hp' : P (e.symm p) := (hP _).mpr (by simpa only [e.apply_symm_apply] using (Finset.mem_filter.mp hp).2)
  have hnonempty : (Finset.univ.filter P).Nonempty := ⟨e.symm p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp'⟩⟩
  refine ⟨hnonempty,?_,?_⟩
  · change (∑ c : C, if P c then 1/((Finset.univ.filter P).card:ℝ) else 0)=1
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hc : ((Finset.univ.filter P).card:ℝ) ≠ 0 := by exact_mod_cast hnonempty.card_ne_zero
    field_simp
  · intro ω
    have heq := uniform_conditioned_equiv_product_marginal e P Q hP ω
    rw [heq]
    exact hpoint ω
end BinaryAdjacencyRank
