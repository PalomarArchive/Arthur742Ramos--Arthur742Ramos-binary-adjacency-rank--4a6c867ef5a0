module
public import BinaryAdjacencyRank.RegisteredProtectedSup
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- A terminal class has one fixed registered linear image. Genericity
protects its full extension with the reserve span, and every candidate has
the same registered image and the same exact dimension cost. -/
theorem terminal_registered_protected_trace_space {Ω C E : Type*}
    [DecidableEq Ω] [AddCommGroup C] [Module (ZMod 2) C] [Module.Finite (ZMod 2) C]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (T : Finset Ω) (hT : T.Nonempty)
    (F : Ω → C →ₗ[ZMod 2] (E × ZMod 2)) (g : C →ₗ[ZMod 2] (E × ZMod 2))
    (K : Submodule (ZMod 2) C)
    (hreg : ∀ ω ∈ T, ∀ c ∈ K, F ω c = g c)
    (D : Submodule (ZMod 2) E) (S : Finset E) (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ ω ∈ T, ∀ c : C, c ≠ 0 → (F ω c).1 ∉ (D:Set E).toFinset+S+S) :
    let L := fun ω => (LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω)
    let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
    (∀ ω ∈ T, K.map (L ω) = H) ∧
      IsProtected (D ⊔ H) S ∧ Disjoint D H ∧
      Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ H : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K ∧
      ∀ ω ∈ T, ∀ c ∈ K, L ω c ∈ D ⊔ H := by
  let L := fun ω => (LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω)
  let Lg := (LinearMap.fst (ZMod 2) E (ZMod 2)).comp g
  let H := K.map Lg
  have heq (ω : Ω) (hω : ω ∈ T) (c : C) (hc : c ∈ K) : L ω c = Lg c :=
    congrArg Prod.fst (hreg ω hω c hc)
  have hmap (ω : Ω) (hω : ω ∈ T) : K.map (L ω) = H := by
    ext x
    constructor
    · intro hx
      obtain ⟨c,hc,hcx⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨c,hc,(heq ω hω c hc).symm.trans hcx⟩
    · intro hx
      obtain ⟨c,hc,hcx⟩ := Submodule.mem_map.mp hx
      exact Submodule.mem_map.mpr ⟨c,hc,(heq ω hω c hc).trans hcx⟩
  obtain ⟨ω₀,hω₀⟩ := hT
  have hs := generic_registered_protected_structure (L ω₀) D S hD hS
    (fun c hc => hgeneric ω₀ hω₀ c hc) K
  rw [hmap ω₀ hω₀] at hs
  refine ⟨hmap,hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_⟩
  intro ω hω c hc
  apply Submodule.mem_sup_right
  have hx : L ω c ∈ K.map (L ω) := Submodule.mem_map.mpr ⟨c,hc,rfl⟩
  rw [hmap ω hω] at hx
  exact hx
end BinaryAdjacencyRank
