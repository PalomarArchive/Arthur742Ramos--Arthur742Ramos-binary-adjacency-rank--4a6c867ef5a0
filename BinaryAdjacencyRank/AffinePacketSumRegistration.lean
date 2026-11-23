module
public import BinaryAdjacencyRank.TerminalRegistration
public import Mathlib.LinearAlgebra.BilinearMap
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The sum of literal affine adjacency row records is a linear image
of the sum of the original labels, including its constant coordinate. -/
theorem sum_affine_adjacency_records {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) (a : V) (x : I → V) :
    (∑ i, ((B (x i)).comp U.subtype,B (x i) a)) =
      ((B (∑ i, x i)).comp U.subtype,B (∑ i, x i) a) := by
  let A : V →ₗ[ZMod 2] (Module.Dual (ZMod 2) U × ZMod 2) :=
    (B.compl₂ U.subtype).prod (B.flip a)
  change (∑ i, A (x i)) = A (∑ i, x i)
  exact (map_sum A x Finset.univ).symm

/-- The actual original-label sum record forces the all-ones coefficient
into every positive flat terminal code for affine adjacency records. -/
theorem affine_packet_sum_record_registered (m : ℕ) {Ω V : Type*}
    [DecidableEq Ω] [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (U : Submodule (ZMod 2) V) (a W : V)
    (label : Ω → V) (T : Finset (Fin m → Ω)) (ν : (Fin m → Ω) → ℝ)
    (hmass : 0 < ∑ ω ∈ T, ν ω)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2]
      (Module.Dual (ZMod 2) U × ZMod 2))
    (hF : ∀ ω c, F ω c = ∑ j, c j • ((B (label (ω j))).comp U.subtype,B (label (ω j)) a))
    (K : Submodule (ZMod 2) (Fin m → ZMod 2)) (α : ℝ) (hα : α < 1)
    (hflat : ∀ c ∉ K, ∀ z,
      (∑ ω ∈ T.filter (fun ω => F ω c = z), ν ω) ≤ α*(∑ ω ∈ T, ν ω))
    (hrecord : ∀ ω ∈ T, (∑ j, label (ω j)) = W) :
    (fun _ : Fin m => (1:ZMod 2)) ∈ K := by
  apply terminal_constant_combination_registered ν T hmass (fun c ω => F ω c) (K:Set (Fin m → ZMod 2))
    α hα ?_ (fun _ => 1) ((B W).comp U.subtype,B W a)
  · intro ω hω
    rw [hF]
    simp only [one_smul]
    rw [sum_affine_adjacency_records,hrecord ω hω]
  · intro c hc z
    have hh := hflat c hc z
    apply le_of_eq_of_le ?_ hh
    apply congrArg (fun S : Finset (Fin m → Ω) => ∑ ω ∈ S, ν ω)
    ext ω
    simp only [Finset.mem_filter]

end BinaryAdjacencyRank
