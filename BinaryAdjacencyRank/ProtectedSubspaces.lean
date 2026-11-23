module

public import BinaryAdjacencyRank.StatementDefinitions

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The intersection formulation of protection gives its pointwise form. -/
theorem protected_eq_zero {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S)
    (x : A) (hxD : x ∈ D) (hxS : x ∈ S + S) : x = 0 := by
  have hx : x ∈ (D : Set A) ∩ ((S + S : Finset A) : Set A) := ⟨hxD, hxS⟩
  rw [show (D : Set A) ∩ ((S + S : Finset A) : Set A) = {0} from hD] at hx
  exact Set.mem_singleton_iff.mp hx

/-- With zero in the spectrum, every nonzero protected row is outside it. -/
theorem protected_nonzero_not_mem {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S)
    (hS : (0 : A) ∈ S) (x : A) (hxD : x ∈ D) (hx : x ≠ 0) : x ∉ S := by
  intro hxS
  apply hx
  apply protected_eq_zero D S hD x hxD
  exact Finset.mem_add.mpr ⟨x, hxS, 0, hS, add_zero x⟩

/-- Every coset of a protected binary subspace meets the spectrum at most
once. This is the uniqueness needed in the trace-cell Fourier expansion. -/
theorem protected_coset_unique {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (D : Submodule (ZMod 2) A) (S : Finset A) (hD : IsProtected D S)
    (L h k : A) (hh : h ∈ D) (hk : k ∈ D)
    (hLS : L + h ∈ S) (hKS : L + k ∈ S) : h = k := by
  have hsum : h + k = (L + h) + (L + k) := by
    calc
      _ = (L + L) + (h + k) := by rw [ZModModule.add_self, zero_add]
      _ = _ := by abel
  have hzero : h + k = 0 := protected_eq_zero D S hD _ (D.add_mem hh hk)
    (Finset.mem_add.mpr ⟨L + h, hLS, L + k, hKS, hsum.symm⟩)
  calc
    h = (h + k) + k := by rw [add_assoc, ZModModule.add_self, add_zero]
    _ = k := by rw [hzero, zero_add]

/-- The trivial row subspace is protected whenever the spectrum contains
zero. This starts the reserve-installation induction. -/
theorem protected_bot {A : Type*} [AddCommGroup A] [Module (ZMod 2) A]
    (S : Finset A) (hS : (0 : A) ∈ S) : IsProtected (⊥ : Submodule (ZMod 2) A) S := by
  ext x
  constructor
  · intro hx
    exact Set.mem_singleton_iff.mpr (by simpa using hx.1)
  · intro hx
    have heq := Set.mem_singleton_iff.mp hx
    subst x
    exact ⟨Submodule.zero_mem _, Finset.mem_add.mpr ⟨0, hS, 0, hS, zero_add 0⟩⟩

end BinaryAdjacencyRank
