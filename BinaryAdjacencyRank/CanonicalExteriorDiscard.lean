module
public import BinaryAdjacencyRank.CanonicalAmbientMarginals
public import BinaryAdjacencyRank.SourceReferenceErrorScales
public import BinaryAdjacencyRank.FiniteConditionalTransport
public import BinaryAdjacencyRank.FiniteConditionalDensity
public import BinaryAdjacencyRank.FiniteProductConditioning
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Product discard bounds for a different physical packet family at
every fixed exterior integrate under the one actual canonical reference
law. The number of exterior configurations incurs no entropy cost. -/
theorem eventually_canonical_exterior_packet_discard (c₀ C₁ b κ : ℝ)
    (hc₀ : 0 < c₀) (hc₀small : c₀ ≤ 1/10) (hC₁ : 16 ≤ C₁)
    (hb : b ≤ 1/10000) (hbτ : 3*b ≤ (c₀/240000)/4) :
    ∀ᶠ r : ℝ in atTop, ∀ (N : ℕ) [NeZero N] (G : SimpleGraph (Fin N)) (F : ℝ)
      (scales : SourceScales r (Real.log N) F c₀ C₁ b (c₀/240000))
      (pattern : SourceReservePattern r (scales.g*scales.m) (scales.g*scales.ell)
        (sourceCorrectionBudget r scales.g scales.m))
      (data : CanonicalReserveData G pattern c₀ C₁ κ F),
      (binaryRank G:ℝ) ≤ Real.log N*F →
    ∀ {E : Type} [Fintype E]
      (p : (Fin scales.m ⊕ E) ↪ (Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell))),
      scales.ell ≤ scales.g*scales.m+scales.g*scales.ell-Fintype.card (Fin scales.m ⊕ E) →
    ∀ (bad : (Fin scales.m → Fin N) → (E → Fin N) → Prop) (δ : ℝ),
      (∀ η : E → Fin N,
        (∑ ω : Fin scales.m → Fin N, if bad ω η then
          (∏ j, if ω j ∈ canonicalMainCell data (p (.inl j)) then
            (1:ℝ)/(canonicalMainCell data (p (.inl j))).card else 0) else 0) ≤ δ) →
      (∑ x : canonicalReferenceConfigurations data,
        if bad (fun j => (x (p (.inl j))).val) (fun i => (x (p (.inr i))).val)
        then canonicalReferenceLaw data x else 0) ≤ 2*δ := by
  filter_upwards [eventually_uniform_canonical_ambient_marginals c₀ C₁ b κ
      hc₀ hc₀small hC₁ hb hbτ,eventually_source_reference_error_scales] with r hmarg herr
  intro N instN G F scales pattern data hrank E instE p hp bad δ hbad
  classical
  let μ := fun (q : Fin (scales.g*scales.m) ⊕ Fin (scales.g*scales.ell)) (v : Fin N) =>
    if v ∈ canonicalMainCell data q then (1:ℝ)/(canonicalMainCell data q).card else 0
  let expose := fun x : canonicalReferenceConfigurations data => fun a => (x (p a)).val
  let ν := fun ω : (Fin scales.m ⊕ E) → Fin N =>
    ∑ x, if expose x=ω then canonicalReferenceLaw data x else 0
  let P := fun ω : (Fin scales.m ⊕ E) → Fin N =>
    bad (fun j => ω (.inl j)) (fun i => ω (.inr i))
  let w := fun ω : (Fin scales.m ⊕ E) → Fin N => ∏ a, μ (p a) (ω a)
  have hμ (q) (v) : 0 ≤ μ q v := by
    dsimp only [μ]
    split_ifs
    · exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
    · rfl
  have hμmass (q) : ∑ v, μ q v=1 :=
    uniform_bank_mass _ ⟨data.main_base q,data.main_cell q⟩
  have hρ := (herr _ _ scales.fourier_lower scales.z_lower_power).2.2.2
  have hdensity (ω) : ν ω ≤ 2*w ω := by
    have hh := (hmarg N G F scales pattern data hrank p hp ω).2
    have hw : 0 ≤ w ω := Finset.prod_nonneg (fun a _ => hμ (p a) (ω a))
    have hh' : ν ω ≤ (1+4*Real.exp (-20*Real.log r))*w ω := by
      convert hh using 1 <;> congr!
    exact hh'.trans (mul_le_mul_of_nonneg_right (by linarith only [hρ]) hw)
  have hpush : (∑ x : canonicalReferenceConfigurations data,
      if P (expose x) then canonicalReferenceLaw data x else 0)=
      ∑ ω, if P ω then ν ω else 0 := by
    have hh := finite_pushforward_expectation (canonicalReferenceLaw data) expose
      (fun ω => if P ω then (1:ℝ) else 0)
    simp only [mul_ite,mul_one,mul_zero] at hh
    convert hh using 1 <;> congr!
  have hprod : (∑ ω, if P ω then w ω else 0) ≤ δ := by
    have hs := finite_product_split_event
      (fun j : Fin scales.m => μ (p (.inl j))) (fun i : E => μ (p (.inr i))) P
    have hw (ω : (Fin scales.m ⊕ E) → Fin N) :
        (∏ a, Sum.elim (fun j => μ (p (.inl j))) (fun i => μ (p (.inr i))) a (ω a))=w ω := by
      apply Finset.prod_congr rfl
      intro a _
      cases a <;> rfl
    simp_rw [hw] at hs
    rw [hs]
    have hmass : (∑ η : E → Fin N, ∏ i, μ (p (.inr i)) (η i))=1 := by
      rw [← Fintype.prod_sum]
      simp only [hμmass,Finset.prod_const_one]
    calc
      _ ≤ ∑ η : E → Fin N, (∏ i, μ (p (.inr i)) (η i))*δ := by
        apply Finset.sum_le_sum
        intro η _
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun i _ => hμ (p (.inr i)) (η i)))
        convert hbad η using 1 <;> congr!
      _ = δ := by rw [← Finset.sum_mul,hmass,one_mul]
  have hbound := (finite_event_mass_of_density_bound w ν 2 hdensity P).trans
    (mul_le_mul_of_nonneg_left hprod (by norm_num : (0:ℝ) ≤ 2))
  rw [← hpush] at hbound
  convert hbound using 1 <;> congr!
end BinaryAdjacencyRank
