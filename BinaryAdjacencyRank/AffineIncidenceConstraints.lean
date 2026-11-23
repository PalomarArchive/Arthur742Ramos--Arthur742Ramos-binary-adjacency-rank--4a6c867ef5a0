module
public import BinaryAdjacencyRank.PacketRecordCount
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The literal coefficient test on an affine incidence row is its
registered linear form evaluated at the row label plus its constant bit. -/
theorem affine_incidence_coefficient_identity {J V : Type*} [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : J → Module.Dual (ZMod 2) V) (c v : J → ZMod 2) (x : V) :
    (∑ j, v j * (L j x + c j)) = (∑ j, v j • L j) x + ∑ j, v j * c j := by
  simp only [mul_add, Finset.sum_add_distrib, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- The full affine registered vector determines each actual row test. -/
theorem registered_affine_incidence_identity {J V : Type*} [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : J → Module.Dual (ZMod 2) V) (c v : J → ZMod 2)
    (g : Module.Dual (ZMod 2) V × ZMod 2)
    (hreg : (∑ j, v j • (L j, c j)) = g) (x : V) :
    (∑ j, v j * (L j x + c j)) = g.1 x + g.2 := by
  have hL : (∑ j, v j • L j) = g.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst] using congrArg Prod.fst hreg
  have hc : (∑ j, v j * c j) = g.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd hreg
  rw [affine_incidence_coefficient_identity, hL, hc]

/-- All candidates in one terminal class have the prescribed actual
row equations and tagged column sums after fixing the protected traces. -/
theorem physical_affine_incidence_constraints {A I J V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : A → J → Module.Dual (ZMod 2) V) (c : A → J → ZMod 2)
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (g : (J → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hreg : ∀ a v, v ∈ K → (∑ j, v j • (L a j, c a j)) = g v)
    (x x₀ : I → V) (W : V) (hW : (∑ i, x i) = W)
    (htrace : ∀ i v, v ∈ K → (g v).1 (x i) = (g v).1 (x₀ i))
    (parity : J → ZMod 2)
    (hp : ∀ a j, L a j W + (Fintype.card I : ZMod 2) * c a j = parity j) (a : A) :
    (∀ i v, v ∈ K → (∑ j, v j * (L a j (x i) + c a j)) = (g v).1 (x₀ i) + (g v).2) ∧
      ∀ j, (∑ i, (L a j (x i) + c a j)) = parity j := by
  constructor
  · intro i v hv
    rw [registered_affine_incidence_identity (L a) (c a) v (g v) (hreg a v hv), htrace i v hv]
  · intro j
    rw [affine_column_parity_from_sum (L a j) (c a j) x W hW]
    exact hp a j

/-- The physical incidence matrix belongs to the genuine affine fibre
with the reference row traces and fixed column parity vector. -/
theorem physical_affine_incidence_fibre {A I J V : Type*} [Fintype I] [Fintype J]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : A → J → Module.Dual (ZMod 2) V) (c : A → J → ZMod 2)
    (K : Submodule (ZMod 2) (J → ZMod 2))
    (g : (J → ZMod 2) →ₗ[ZMod 2] (Module.Dual (ZMod 2) V × ZMod 2))
    (hreg : ∀ a v, v ∈ K → (∑ j, v j • (L a j, c a j)) = g v)
    (e : (J → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (J → ZMod 2))
    (he : ∀ v row, e v row = ∑ j, v j * row j)
    (x x₀ : I → V) (W : V) (hW : (∑ i, x i) = W)
    (htrace : ∀ i v, v ∈ K → (g v).1 (x i) = (g v).1 (x₀ i))
    (parity : J → ZMod 2)
    (hp : ∀ a j, L a j W + (Fintype.card I : ZMod 2) * c a j = parity j)
    (a a₀ : A) :
    (∑ i, (fun j => L a j (x i) + c a j)) = parity ∧
      ∀ i φ, φ ∈ K.map e.toLinearMap →
        φ (fun j => L a j (x i) + c a j) = φ (fun j => L a₀ j (x₀ i) + c a₀ j) := by
  obtain ⟨hrow, hcol⟩ := physical_affine_incidence_constraints L c K g hreg x x₀ W hW htrace parity hp a
  constructor
  · funext j
    simpa only [Finset.sum_apply] using hcol j
  · intro i φ hφ
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hφ
    change (e v) (fun j => L a j (x i) + c a j) = (e v) (fun j => L a₀ j (x₀ i) + c a₀ j)
    rw [he, he, hrow i v hv,
      registered_affine_incidence_identity (L a₀) (c a₀) v (g v) (hreg a₀ v hv)]
end BinaryAdjacencyRank
