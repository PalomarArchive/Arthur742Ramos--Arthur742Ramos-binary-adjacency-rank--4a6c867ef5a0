module
public import BinaryAdjacencyRank.UniformReferenceTransport
public import BinaryAdjacencyRank.DependentConfigurationSplit
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A single dependent product law conditioned on its row sum has the
claimed density on every role block leaving the specified moment and gap
blocks unexposed. The law is independent of the coordinate partition. -/
theorem uniform_sum_reference_block_marginal {S P I J W : Type*}
    [Fintype S] [Fintype P] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W) (e : P ⊕ (I ⊕ J) ≃ S)
    (E₀ g ε : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-g))
    (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧ ∀ ω : ∀ p, X (e (.inl p)),
      (1-4*ε)*(1/(Fintype.card (∀ p, X (e (.inl p))):ℝ)) ≤
        (∑ c, if (fun p => c (e (.inl p)))=ω then ν c else 0) ∧
      (∑ c, if (fun p => c (e (.inl p)))=ω then ν c else 0) ≤
        (1+4*ε)*(1/(Fintype.card (∀ p, X (e (.inl p))):ℝ)) := by
  classical
  obtain ⟨ec,hp,hq,hsum⟩ := exists_dependent_configuration_split X e raw
  let total := fun c : ∀ s, X s => (∑ s, raw s (c s))-target
  let unraw := fun i : I ⊕ J => raw (e (.inr i))
  let exposed := fun ω : ∀ p, X (e (.inl p)) => ∑ p, raw (e (.inl p)) (ω p)
  have htotal (c : ∀ s, X s) : total c=(∑ i, unraw i ((ec c).2 i))+exposed (ec c).1+(-target) := by
    dsimp only [total,unraw,exposed]
    rw [hsum]
    abel
  have hrow (i : I ⊕ J) (x : X (e (.inr i))) :
      (LinearMap.id : W →ₗ[ZMod 2] W) (unraw i x)=unraw i x-(0:W) := by simp
  have hshift (ω : ∀ p, X (e (.inl p))) :
      (LinearMap.id : W →ₗ[ZMod 2] W) (exposed ω)=exposed ω-(0:W) := by simp
  have hw : (LinearMap.id : W →ₗ[ZMod 2] W) (-target)=
      (∑ _i : I ⊕ J, (0:W))+0+(-target) := by simp
  have hh := physical_reference_global_exposed_marginal (LinearMap.id : W →ₗ[ZMod 2] W)
    Function.injective_id ec total unraw (fun _ => 0) (-target) unraw hrow exposed 0 exposed
    htotal hshift (-target) hw E₀ g ε hε hεhalf
    (fun i => hmoment (e (.inr (.inl i))))
    (fun j => hgap (e (.inr (.inr j)))) hmix
  have hproj (c : ∀ s, X s) : (ec c).1=(fun p => c (e (.inl p))) := funext (hp c)
  simpa only [total,sub_eq_zero,hproj] using hh
end BinaryAdjacencyRank
