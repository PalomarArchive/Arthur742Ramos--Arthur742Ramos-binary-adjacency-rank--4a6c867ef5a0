module
public import BinaryAdjacencyRank.UniformAffineEdgeLaw
public import BinaryAdjacencyRank.ReferenceEdgeCovariances
public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The physical trace-bank Fourier/atom estimates and the actual exposed
reference density imply the shared-edge covariance bound used in group variance. -/
theorem physical_bank_reference_shared_edge_covariance {Ω X V : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype X]
    [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype (Module.Dual (ZMod 2) V)] [DecidableEq (Module.Dual (ZMod 2) V)]
    (μ₀ : X → ℝ) (hμ₀ : ∀ x, 0 ≤ μ₀ x) (hmass₀ : ∑ x, μ₀ x = 1)
    (banks : Bool → Finset Ω) (hbank : ∀ b, (banks b).Nonempty) (f : Ω → V)
    (L : X → Module.Dual (ZMod 2) V) (c : X → ZMod 2) (edge : X → Ω → ℝ)
    (hedge : ∀ x y, edge x y = if L x (f y)+c x = 1 then 1 else 0)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) (S : Finset (Module.Dual (ZMod 2) V))
    (p δ ρ : ℝ) (hp : 0 ≤ p) (hδ : 0 ≤ δ)
    (hatom : ∀ w, (∑ x, if L x = w then μ₀ x else 0) ≤ p)
    (hfourier : ∀ b w, w ∉ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S → |binaryFourier f (banks b) w| ≤ δ)
    (ν : X × (Ω × Ω) → ℝ) (hν : ∀ xyz, 0 ≤ ν xyz) (hνmass : ∑ xyz, ν xyz = 1)
    (hdensity : ∀ xyz, |ν xyz-μ₀ xyz.1*(if xyz.2.1 ∈ banks false then (1 : ℝ)/(banks false).card else 0)*
      (if xyz.2.2 ∈ banks true then (1 : ℝ)/(banks true).card else 0)| ≤
        ρ*(μ₀ xyz.1*(if xyz.2.1 ∈ banks false then (1 : ℝ)/(banks false).card else 0)*
          (if xyz.2.2 ∈ banks true then (1 : ℝ)/(banks true).card else 0))) :
    |(∑ xyz, ν xyz*edge xyz.1 xyz.2.1*edge xyz.1 xyz.2.2)-
      (∑ xyz, ν xyz*edge xyz.1 xyz.2.1)*(∑ xyz, ν xyz*edge xyz.1 xyz.2.2)| ≤
        4*(δ/2+((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p))+3*ρ := by
  classical
  let μ : Bool → Ω → ℝ := fun b y => if y ∈ banks b then 1/((banks b).card : ℝ) else 0
  let bad : X → Prop := fun x => L x ∈ (D : Set (Module.Dual (ZMod 2) V)).toFinset+S
  let η : ℝ := ((((2^Module.finrank (ZMod 2) D)*S.card : ℕ) : ℝ)*p)
  have hμ (b : Bool) (y : Ω) : 0 ≤ μ b y := by dsimp only [μ]; split_ifs <;> positivity
  have hmass (b : Bool) : (∑ y, μ b y) = 1 := uniform_bank_mass (banks b) (hbank b)
  have he (x : X) (y : Ω) : 0 ≤ edge x y ∧ edge x y ≤ 1 := by
    rw [hedge]
    split_ifs <;> norm_num
  have hbad : (∑ x, if bad x then μ₀ x else 0) ≤ η :=
    protected_single_spectrum_exception_bound μ₀ L D S p hp hatom
  have hmean (b : Bool) (x : X) (hx : ¬bad x) : |(∑ y, μ b y*edge x y)-1/2| ≤ δ/2 := by
    simp only [hedge]
    exact uniform_physical_affine_edge_mean_bound f (banks b) (hbank b) (L x) (c x) δ (hfourier b (L x) hx)
  exact reference_shared_edge_covariance_bound μ₀ (μ false) (μ true) hμ₀ (hμ false) (hμ true)
    hmass₀ (hmass false) (hmass true) edge edge he he bad (δ/2) η ρ (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) hp) hbad (hmean false) (hmean true) ν hν hνmass hdensity
end BinaryAdjacencyRank
