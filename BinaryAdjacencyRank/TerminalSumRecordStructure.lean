module
public import BinaryAdjacencyRank.TerminalProtectedTraceSpace
public import BinaryAdjacencyRank.TerminalRegistration
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Actual sum records and flat generic terminal classes supply the
all-ones codeword and one common enlarged protected trace space, with
exact dimension, simultaneously for every candidate in the class. -/
theorem terminal_sum_record_protected_structure (m : ℕ) {Ω V E : Type*}
    [DecidableEq Ω] [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype E] [AddCommGroup E] [Module (ZMod 2) E]
    (A : V →ₗ[ZMod 2] (E × ZMod 2)) (label : Ω → V) (W : V)
    (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ) (hmass : 0 < ∑ ω ∈ T, ν ω)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • A (label (ω j)))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2))
    (g : (Fin m → ZMod 2) →ₗ[ZMod 2] (E × ZMod 2))
    (hreg : ∀ ω ∈ T, ∀ c ∈ K, F ω c = g c)
    (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ z, (∑ ω ∈ T.filter (fun ω => F ω c = z), ν ω) ≤ α*(∑ ω ∈ T, ν ω))
    (hrecord : ∀ ω ∈ T, (∑ j, label (ω j)) = W)
    (D : Submodule (ZMod 2) E) (S : Finset E) (hD : IsProtected D S) (hS : 0 ∈ S)
    (hgeneric : ∀ ω ∈ T, ∀ c : Fin m → ZMod 2, c ≠ 0 → (F ω c).1 ∉ (D:Set E).toFinset+S+S) :
    let L := fun ω => (LinearMap.fst (ZMod 2) E (ZMod 2)).comp (F ω)
    let H := K.map ((LinearMap.fst (ZMod 2) E (ZMod 2)).comp g)
    (fun _ : Fin m => (1:ZMod 2)) ∈ K ∧ (∀ ω ∈ T, K.map (L ω) = H) ∧
      IsProtected (D ⊔ H) S ∧ Disjoint D H ∧
      Module.finrank (ZMod 2) H = Module.finrank (ZMod 2) K ∧
      Module.finrank (ZMod 2) (D ⊔ H : Submodule (ZMod 2) E) =
        Module.finrank (ZMod 2) D+Module.finrank (ZMod 2) K ∧
      ∀ ω ∈ T, ∀ c ∈ K, L ω c ∈ D ⊔ H := by
  have hT : T.Nonempty := by
    by_contra h
    have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [he] at hmass
    simpa using hmass
  have hconst (ω : Fin m → Ω) (hω : ω ∈ T) : F ω (fun _ => 1) = A W := by
    rw [hF]
    simp only [one_smul]
    rw [← map_sum,hrecord ω hω]
  have hones : (fun _ : Fin m => (1:ZMod 2)) ∈ K := by
    apply terminal_constant_combination_registered ν T hmass (fun c ω => F ω c) (K:Set (Fin m → ZMod 2))
      α hα ?_ (fun _ => 1) (A W)
    · exact hconst
    · intro c hc z
      have hh := hflat c hc z
      apply le_of_eq_of_le ?_ hh
      apply congrArg (fun B : Finset (Fin m → Ω) => ∑ ω ∈ B, ν ω)
      ext ω
      simp only [Finset.mem_filter]
  exact ⟨hones,terminal_registered_protected_trace_space T hT F g K hreg D S hD hS hgeneric⟩
end BinaryAdjacencyRank
