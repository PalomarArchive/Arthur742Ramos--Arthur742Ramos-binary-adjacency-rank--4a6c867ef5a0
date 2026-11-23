module
public import BinaryAdjacencyRank.AffineNeighborMeans
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The uniform physical bank's character expectation is its literal
Fourier average, including every repeated physical label. -/
theorem uniform_physical_character_expectation {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (L : Module.Dual (ZMod 2) V) :
    (∑ x, (if x ∈ A then 1/(A.card : ℝ) else 0)*binarySign (L (f x))) = binaryFourier f A L := by
  simp only [ite_mul,zero_mul,one_div_mul_eq_div]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [← Finset.sum_div]
  rfl

/-- The actual uniform physical affine-edge law has half-mean error at
most half its supplied Fourier error. -/
theorem uniform_physical_affine_edge_mean_bound {Ω V : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V]
    (f : Ω → V) (A : Finset Ω) (hA : A.Nonempty) (L : Module.Dual (ZMod 2) V)
    (c : ZMod 2) (δ : ℝ) (hfourier : |binaryFourier f A L| ≤ δ) :
    |(∑ x, (if x ∈ A then 1/(A.card : ℝ) else 0)*
      (if L (f x)+c = 1 then (1 : ℝ) else 0))-1/2| ≤ δ/2 := by
  have hh := binary_affine_edge_mean_bias (fun x : Ω => if x ∈ A then 1/(A.card : ℝ) else 0)
    (uniform_bank_mass A hA) (fun x => L (f x)) c
  rw [uniform_physical_character_expectation] at hh
  rw [hh]
  linarith only [hfourier]
end BinaryAdjacencyRank
