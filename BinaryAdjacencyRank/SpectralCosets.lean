module

public import BinaryAdjacencyRank.BinaryCharacters

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Two row tests whose shifted forms hit the same spectrum differ by a
class whose form lies in S+S. This is the coset relation in Lemma 5. -/
theorem spectral_hits_same_coset {B E : Type*} [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (φ : B →ₗ[ZMod 2] E) (S : Finset E) (T : Submodule (ZMod 2) B)
    (hT : ∀ x, φ x ∈ S + S → x ∈ T) (ξ : E) (x y : B)
    (hx : ξ + φ x ∈ S) (hy : ξ + φ y ∈ S) : x - y ∈ T := by
  apply hT
  have heq : φ (x - y) = (ξ + φ x) + (ξ + φ y) := by
    rw [ZModModule.sub_eq_add, map_add]
    calc
      _ = (ξ + ξ) + (φ x + φ y) := by rw [ZModModule.add_self, zero_add]
      _ = _ := by abel
  rw [heq]
  exact Finset.mem_add.mpr ⟨ξ + φ x, hx, ξ + φ y, hy, rfl⟩

/-- Once a frequency hits a test from one coset, it misses every row test
outside that coset. -/
theorem spectral_hit_excludes_other_coset {B E : Type*} [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (φ : B →ₗ[ZMod 2] E) (S : Finset E) (T : Submodule (ZMod 2) B)
    (hT : ∀ x, φ x ∈ S + S → x ∈ T) (ξ : E) (v x y : B)
    (hx : x - v ∈ T) (hy : y - v ∉ T) (hhit : ξ + φ x ∈ S) : ξ + φ y ∉ S := by
  intro hhitY
  have hxy := spectral_hits_same_coset φ S T hT ξ x y hhit hhitY
  apply hy
  have heq : y - v = (x - v) - (x - y) := by abel
  rw [heq]
  exact T.sub_mem hx hxy

end BinaryAdjacencyRank
