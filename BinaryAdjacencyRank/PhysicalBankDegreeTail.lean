module
public import BinaryAdjacencyRank.AffineNeighborMeans
public import BinaryAdjacencyRank.ConditionalDegreeConcentration
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- Actual uniform physical row banks obey the conditional-center degree
tail from their trace-cell Fourier and center-form atom bounds. -/
theorem physical_bank_reference_degree_tail {I Ω X V : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (banks : I → Finset Ω) (hbank : ∀ i, (banks i).Nonempty) (f : Ω → V)
    (L : X → Module.Dual (ZMod 2) V) (c : X → ZMod 2)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) (S : Finset (Module.Dual (ZMod 2) V))
    (p δ ε C : ℝ) (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hatom : ∀ w, (∑ x, if L x = w then μ₀ x else 0) ≤ p)
    (hfourier : ∀ i w, w ∉ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S → |binaryFourier f (banks i) w| ≤ δ)
    (ν : X × (I → Ω) → ℝ)
    (hdensity : ∀ xy, ν xy ≤ C*(μ₀ xy.1*∏ i,
      if xy.2 i ∈ banks i then (1 : ℝ)/(banks i).card else 0)) :
    (∑ xy : X × (I → Ω), if ε+(Fintype.card I : ℝ)*(δ/2) ≤
      |(∑ i, if L xy.1 (f (xy.2 i))+c xy.1 = 1 then (1 : ℝ) else 0)-(Fintype.card I : ℝ)/2|
      then ν xy else 0) ≤
        C*((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p+
          2*Real.exp (-ε^2/(4*Fintype.card I))) := by
  classical
  let μ : I → Ω → ℝ := fun i y => if y ∈ banks i then 1/((banks i).card : ℝ) else 0
  let edge : X → I → Ω → ℝ := fun x _ y => if L x (f y)+c x = 1 then 1 else 0
  let bad : X → Prop := fun x => L x ∈ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S
  have hμ (i : I) (y : Ω) : 0 ≤ μ i y := by dsimp only [μ]; split_ifs <;> positivity
  have hmass (i : I) : (∑ y, μ i y) = 1 := uniform_bank_mass (banks i) (hbank i)
  have hedge (x : X) (i : I) (y : Ω) : 0 ≤ edge x i y ∧ edge x i y ≤ 1 := by
    dsimp only [edge]
    split_ifs <;> norm_num
  have hbad : (∑ x, if bad x then μ₀ x else 0) ≤
      ((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p) :=
    protected_single_spectrum_exception_bound μ₀ L D S p hp hatom
  have hmean (x : X) (hx : ¬bad x) (i : I) : |(∑ y, μ i y*edge x i y)-1/2| ≤ δ/2 := by
    have hevent : (∑ y, μ i y*edge x i y) =
        (((banks i).filter (fun y => L x (f y)+c x = 1)).card : ℝ)/(banks i).card := by
      dsimp only [edge]
      simp only [mul_ite,mul_one,mul_zero]
      exact uniform_bank_event_mass (banks i) (fun y => L x (f y)+c x = 1)
    rw [hevent]
    exact physical_affine_neighbor_fraction f (banks i) (hbank i) (L x) (c x) δ (hfourier i (L x) hx)
  exact conditional_center_degree_tail μ₀ hμ₀ hmass₀ μ hμ hmass edge hedge bad (δ/2) ε
    ((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p) C (by positivity) hε hC hbad hmean ν hdensity
end BinaryAdjacencyRank
