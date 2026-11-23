module
public import BinaryAdjacencyRank.UniformSumReferenceMarginals
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Any injectively exposed block admits the required moment/gap split of
its complement, with exact cardinalities and unchanged exposed coordinates. -/
theorem exists_injective_exposure_moment_split {S P : Type*} [Fintype S] [Fintype P]
    (p : P ↪ S) (k : ℕ) (hk : k ≤ Fintype.card S-Fintype.card P) :
    ∃ e : P ⊕ (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k)) ≃ S,
      ∀ a, e (.inl a)=p a := by
  classical
  let R := {s : S // s ∉ Set.range p}
  let e₀ : P ⊕ R ≃ S :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range p))
  have hcard : Fintype.card R=Fintype.card S-Fintype.card P := by
    have hh := Fintype.card_congr e₀
    rw [Fintype.card_sum] at hh
    omega
  have heq : Fintype.card (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k))=Fintype.card R := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hcard]
    omega
  let eR : (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k)) ≃ R := Fintype.equivOfCardEq heq
  refine ⟨(Equiv.sumCongr (Equiv.refl P) eR).trans e₀,?_⟩
  intro a
  rfl

/-- The actual sum-conditioned reference law has its uniform density
comparison on any injected collection of roles. The unexposed remainder
is selected internally, so all exposed marginals refer to this one law. -/
theorem uniform_sum_reference_injective_marginal {S P W : Type*}
    [Fintype S] [Fintype P]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (p : P ↪ S) (k : ℕ) (hkpos : 0 < k)
    (hk : k ≤ Fintype.card S-Fintype.card P)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^k ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*(Fintype.card S-Fintype.card P-k:ℕ)) ≤ ε) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω : ∀ a, X (p a),
      (1-4*ε)*(1/(Fintype.card (∀ a, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+4*ε)*(1/(Fintype.card (∀ a, X (p a)):ℝ)) := by
  classical
  letI : NeZero k := ⟨by omega⟩
  let R := {s : S // s ∉ Set.range p}
  let e₀ : P ⊕ R ≃ S :=
    (Equiv.sumCongr (Equiv.ofInjective p p.injective) (Equiv.refl R)).trans
      (Equiv.Set.sumCompl (Set.range p))
  have hcard : Fintype.card R=Fintype.card S-Fintype.card P := by
    have hh := Fintype.card_congr e₀
    rw [Fintype.card_sum] at hh
    omega
  have heq : Fintype.card (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k))=Fintype.card R := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,hcard]
    omega
  let eR : (Fin k ⊕ Fin (Fintype.card S-Fintype.card P-k)) ≃ R := Fintype.equivOfCardEq heq
  let e := (Equiv.sumCongr (Equiv.refl P) eR).trans e₀
  have hh := uniform_sum_reference_block_marginal (I := Fin k)
    (J := Fin (Fintype.card S-Fintype.card P-k)) X raw target e E₀ g ε hε hεhalf
    (by simpa only [Fintype.card_fin] using hmoment) hgap
    (by simpa only [Fintype.card_fin] using hmix)
  exact hh
end BinaryAdjacencyRank
