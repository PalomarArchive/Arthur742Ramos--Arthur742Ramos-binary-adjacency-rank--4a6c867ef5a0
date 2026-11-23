module

public import BinaryAdjacencyRank.CandidateMomentComparison

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Single- and paired-candidate relative atom comparisons imply the
physical rare-event conclusion. The nominal event probability can be as
small as one atom of the full affine incidence space. -/
theorem candidate_zero_event_of_atom_comparisons {R C A : Type*}
    [Fintype R] [Fintype C] [Fintype A] [DecidableEq A] [Nonempty A]
    (μ : R → ℝ) (ν : C → ℝ) (T : R → C → A) (P : Finset A) (hP : P.Nonempty)
    (hμ : ∀ r, 0 ≤ μ r) (hμmass : ∑ r, μ r = 1)
    (hν : ∀ c, 0 ≤ ν c) (hνmass : ∑ c, ν c = 1)
    (good : C → Prop) (Q : C → C → ℝ) (ε η : ℝ)
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η)
    (hgood : 1 - η ≤ ∑ c : C, if good c then ν c else 0)
    (hatom₁ : ∀ c, good c → ∀ a ∈ P,
      (1 - ε) / (Fintype.card A : ℝ) ≤ ∑ r : R, if T r c = a then μ r else 0)
    (hatom₂ : ∀ c c' a b,
      (∑ r : R, if T r c = a ∧ T r c' = b then μ r else 0) ≤
        (1 + ε) * Q c c' / (Fintype.card A : ℝ) ^ 2)
    (hQ : (∑ c : C, ∑ c' : C, ν c * ν c' * Q c c') ≤ 1 + η) :
    (∑ r : R, if (∑ c : C, if T r c ∈ P then ν c else 0) = 0 then μ r else 0) ≤
      3 * (ε + η + ε * η) := by
  let p := (P.card : ℝ) / Fintype.card A
  have hcard : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hp : 0 < p := div_pos (by exact_mod_cast hP.card_pos) hcard
  apply candidate_zero_event_bound μ ν T P hμ hμmass hν hνmass good p ε η hp hε hε₁ hη hgood
  · intro c hc
    rw [finite_event_mass_eq_sum_atoms]
    exact event_mass_ge_of_atom_lower (fun a => ∑ r : R, if T r c = a then μ r else 0)
      P (1 - ε) (hatom₁ c hc)
  · have hpair : ∀ c c', (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0) ≤
        (1 + ε) * Q c c' * p ^ 2 := by
      intro c c'
      let joint : A × A → ℝ := fun ab =>
        ∑ r : R, if (T r c, T r c') = ab then μ r else 0
      have hevent : (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0) =
          ∑ ab ∈ P.product P, joint ab := by
        have hh := finite_event_mass_eq_sum_atoms μ (fun r => (T r c, T r c')) (P.product P)
        have hmem (r : R) : (T r c, T r c') ∈ P.product P ↔ T r c ∈ P ∧ T r c' ∈ P :=
          Finset.mem_product
        simpa only [hmem, joint] using hh
      rw [hevent]
      have hatom : ∀ ab ∈ P.product P, joint ab ≤ (1 + ε) * Q c c' / Fintype.card (A × A) := by
        rintro ⟨a, b⟩ hab
        simpa only [joint, Prod.mk.injEq, Fintype.card_prod, Nat.cast_mul, pow_two] using
          hatom₂ c c' a b
      have hh := event_mass_le_of_atom_upper joint (P.product P) ((1 + ε) * Q c c') hatom
      have hprodcard : (P.product P).card = P.card * P.card := Finset.card_product P P
      rw [hprodcard] at hh
      have hfactor : ((P.card * P.card : ℕ) : ℝ) / Fintype.card (A × A) = p ^ 2 := by
        simp only [Fintype.card_prod, Nat.cast_mul, p, div_pow, pow_two]
        ring
      rw [hfactor] at hh
      exact hh
    have hpoint : ∀ c c', ν c * ν c' *
        (∑ r : R, if T r c ∈ P ∧ T r c' ∈ P then μ r else 0) ≤
        ((1 + ε) * p ^ 2) * (ν c * ν c' * Q c c') := by
      intro c c'
      have hh := mul_le_mul_of_nonneg_left (hpair c c') (mul_nonneg (hν c) (hν c'))
      nlinarith only [hh]
    calc
      _ ≤ ∑ c : C, ∑ c' : C, ((1 + ε) * p ^ 2) * (ν c * ν c' * Q c c') :=
        Finset.sum_le_sum (fun c _ => Finset.sum_le_sum (fun c' _ => hpoint c c'))
      _ = ((1 + ε) * p ^ 2) * (∑ c : C, ∑ c' : C, ν c * ν c' * Q c c') := by
        simp only [Finset.mul_sum]
      _ ≤ ((1 + ε) * p ^ 2) * (1 + η) :=
        mul_le_mul_of_nonneg_left hQ (by positivity)
      _ = _ := by ring

end BinaryAdjacencyRank
