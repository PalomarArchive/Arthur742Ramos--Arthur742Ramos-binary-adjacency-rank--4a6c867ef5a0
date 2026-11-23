module
public import BinaryAdjacencyRank.TerminalRegistration
public import BinaryAdjacencyRank.ProtectedSubspaces
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The genericity test protects the entire registered extension, not
only its separate summands. This is the trace space used for packet rows. -/
theorem protected_sup_generic_registered_image {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype E]
    [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E)
    (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D:Set E).toFinset+S+S)
    (K : Submodule (ZMod 2) V) : IsProtected (D ⊔ K.map L) S := by
  apply Set.ext
  intro y
  constructor
  · rintro ⟨hy,hyS⟩
    obtain ⟨d,hd,l,hl,hdl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨v,hv,hlv⟩ := Submodule.mem_map.mp hl
    subst l
    by_cases hv₀ : v = 0
    · have hLv : L v = 0 := by rw [hv₀,map_zero]
      have hyD : y ∈ D := by rw [← hdl,hLv,add_zero]; exact hd
      exact Set.mem_singleton_iff.mpr (protected_eq_zero D S hD y hyD hyS)
    · exfalso
      apply hgeneric v hv₀
      have he : d+y = L v := by rw [← hdl,← add_assoc,ZModModule.add_self,zero_add]
      rw [← he]
      have hd' : d ∈ (D:Set E).toFinset := Set.mem_toFinset.mpr hd
      have hh : d+y ∈ (D:Set E).toFinset+(S+S) := Finset.mem_add.mpr ⟨d,hd',y,hyS,rfl⟩
      simpa only [add_assoc] using hh
  · intro hy
    have hy₀ := Set.mem_singleton_iff.mp hy
    subst y
    exact ⟨Submodule.zero_mem _,Finset.mem_add.mpr ⟨0,hS,0,hS,zero_add 0⟩⟩

/-- The actual enlarged protected space has the sum of the old and
registered dimensions, with no hidden overlap or extra rank cost. -/
theorem generic_registered_protected_structure {V E : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (L : V →ₗ[ZMod 2] E) (D : Submodule (ZMod 2) E) (S : Finset E)
    (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ v : V, v ≠ 0 → L v ∉ (D:Set E).toFinset+S+S)
    (K : Submodule (ZMod 2) V) :
    IsProtected (D ⊔ K.map L) S ∧ Disjoint D (K.map L) ∧
      Module.finrank (ZMod 2) (K.map L) = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ K.map L : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K := by
  obtain ⟨_,hdisj,hdim⟩ := generic_registered_protected_isomorphism L D S hS hgeneric K
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq D (K.map L)
  rw [hdisj.eq_bot,finrank_bot,add_zero,hdim] at hsum
  exact ⟨protected_sup_generic_registered_image L D S hD hS hgeneric K,hdisj,hdim,hsum⟩
end BinaryAdjacencyRank
