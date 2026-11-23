module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Any product-coordinate density comparison gives its literal
center-and-neighbor density, including positional laws with zero atoms. -/
theorem dependent_star_density_of_coordinate_marginal {C I Ω : Type*}
    [Fintype C] [Fintype I]
    (μ : Unit ⊕ I → Ω → ℝ) (ν : C → ℝ) (f : C → Unit ⊕ I → Ω) (ρ : ℝ)
    (hpoint : ∀ ω : Unit ⊕ I → Ω,
      (1-ρ)*(∏ a, μ a (ω a)) ≤ (∑ c, if f c=ω then ν c else 0) ∧
      (∑ c, if f c=ω then ν c else 0) ≤ (1+ρ)*(∏ a, μ a (ω a))) :
    ∀ xy : Ω × (I → Ω),
      (1-ρ)*(μ (.inl ()) xy.1*∏ i, μ (.inr i) (xy.2 i)) ≤
        (∑ c, if (f c (.inl ()),fun i => f c (.inr i))=xy then ν c else 0) ∧
      (∑ c, if (f c (.inl ()),fun i => f c (.inr i))=xy then ν c else 0) ≤
        (1+ρ)*(μ (.inl ()) xy.1*∏ i, μ (.inr i) (xy.2 i)) := by
  classical
  let e : (Unit ⊕ I → Ω) ≃ Ω × (I → Ω) :=
    (Equiv.sumPiEquivProdPi (fun _ : Unit ⊕ I => Ω)).trans
      (Equiv.prodCongr (Equiv.piUnique (fun _ : Unit => Ω)) (Equiv.refl _))
  intro xy
  have hevent (c : C) : (f c (.inl ()),fun i => f c (.inr i))=xy ↔ f c=e.symm xy := by
    change e (f c)=xy ↔ _
    exact e.apply_eq_iff_eq_symm_apply
  have hprod : (∏ a, μ a ((e.symm xy) a))=μ (.inl ()) xy.1*∏ i, μ (.inr i) (xy.2 i) := by
    rw [Fintype.prod_sum_type,Fintype.prod_unique]
    rfl
  have hh := hpoint (e.symm xy)
  rw [hprod] at hh
  simpa only [hevent] using hh
end BinaryAdjacencyRank
