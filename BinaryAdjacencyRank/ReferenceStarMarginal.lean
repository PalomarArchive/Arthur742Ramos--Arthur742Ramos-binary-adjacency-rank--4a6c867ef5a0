module
public import BinaryAdjacencyRank.InjectiveReferenceMarginals
public import BinaryAdjacencyRank.DependentConfigurationSplit
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Exposing a center and a specified neighbor block gives the exact
star marginal of the same sum-conditioned reference law, compared with
the independent uniform center and dependent neighbor laws. -/
theorem uniform_sum_reference_star_marginal {S I W : Type*}
    [Fintype S] [Fintype I] [DecidableEq I]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (p : (Unit ⊕ I) ↪ S)
    (k : ℕ) (hkpos : 0 < k) (hk : k ≤ Fintype.card S-Fintype.card (Unit ⊕ I))
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^k ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*(Fintype.card S-Fintype.card (Unit ⊕ I)-k:ℕ)) ≤ ε) :
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    ∀ xy : X (p (.inl ())) × (∀ i, X (p (.inr i))),
      (1-4*ε)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) ≤
        (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ∧
      (∑ c, if (c (p (.inl ())),fun i => c (p (.inr i)))=xy then ν c else 0) ≤
        (1+4*ε)*((1/(Fintype.card (X (p (.inl ()))):ℝ))*
          ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ))) := by
  classical
  let A := ∀ a : Unit ⊕ I, X (p a)
  let e : A ≃ X (p (.inl ())) × (∀ i, X (p (.inr i))) :=
    (Equiv.sumPiEquivProdPi (fun a => X (p a))).trans
      (Equiv.prodCongr (Equiv.piUnique (fun u : Unit => X (p (.inl u)))) (Equiv.refl _))
  obtain ⟨_,_,hpoint⟩ := uniform_sum_reference_injective_marginal X raw target p k hkpos hk E₀ g ε
    hε hεhalf hmoment hgap hmix
  dsimp only
  intro xy
  have hmass :
      (1/(Fintype.card A:ℝ))=(1/(Fintype.card (X (p (.inl ()))):ℝ))*
        ∏ i, (1/(Fintype.card (X (p (.inr i))):ℝ)) := by
    rw [dependent_uniform_product_factorization]
    rw [Fintype.prod_sum_type]
    simp only [Fintype.prod_unique]
  have hevent (c : ∀ s, X s) :
      (c (p (.inl ())),fun i => c (p (.inr i)))=xy ↔ (fun a => c (p a))=e.symm xy := by
    change e (fun a => c (p a))=xy ↔ _
    exact e.apply_eq_iff_eq_symm_apply
  have hh := hpoint (e.symm xy)
  simp only [A,Fintype.card_pi,Nat.cast_prod] at hmass
  simp only [Fintype.card_pi,Nat.cast_prod] at hh
  rw [hmass] at hh
  simpa only [hevent] using hh
end BinaryAdjacencyRank
