module
public import BinaryAdjacencyRank.PanelTotalCorrection
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual panel total representation followed by bounded zero-sum
transfers corrects every bounded integer controller defect with even total. -/
theorem exists_even_defect_reserve_correction {J : Type*} [Fintype J]
    (t k m M : ℕ) (ht : 0 < t) (hpairs : k+m ≤ M)
    (hcapacity : t*M ≤ 2*(m*2^k))
    (ℓ : (Fin k ⊕ Fin m) → Fin t → ℤ)
    (hlo : ∀ j : Fin k, (∑ i, ℓ (Sum.inl j) i) = 2*(2 : ℤ)^(j : ℕ))
    (hhi : ∀ j : Fin m, (∑ i, ℓ (Sum.inr j) i) = 2*(2 : ℤ)^k)
    (hℓ : ∀ j i, |(ℓ j i : ℝ)-(∑ a, (ℓ j a : ℝ))/t| ≤ 1)
    (v : J → Fin t → ℤ) (cap : J → ℕ)
    (htransfer : ∀ w : Fin t → ℤ, (∑ i, w i) = 0 →
      (∀ i, |(w i : ℝ)| ≤ 3*(M : ℝ)) →
      ∃ a : J → ℤ, (∀ j, |a j| ≤ (cap j : ℤ)) ∧ ∀ i, w i = ∑ j, a j*v j i)
    (u : Fin t → ℤ) (hu : ∀ i, |u i| ≤ (M : ℤ)) (heven : Even (∑ i, u i)) :
    ∃ (δ : (Fin k ⊕ Fin m) → ℤ) (a : J → ℤ),
      (∀ j, δ j = -1 ∨ δ j = 0 ∨ δ j = 1) ∧ (∀ j, |a j| ≤ (cap j : ℤ)) ∧
      ∀ i, u i = (∑ j, δ j*ℓ j i)+(∑ j, a j*v j i) := by
  classical
  obtain ⟨z,hz⟩ := heven
  have hsum : (∑ i, u i) = 2*z := by linarith only [hz]
  have htotal : |∑ i, u i| ≤ (t : ℤ)*M := by
    calc
      _ ≤ ∑ i, |u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin t, (M : ℤ) := Finset.sum_le_sum (fun i _ => hu i)
      _ = _ := by simp
  have hzcap : |z| ≤ (m*2^k : ℕ) := by
    have hc : (t : ℤ)*M ≤ 2*((m*2^k : ℕ) : ℤ) := by exact_mod_cast hcapacity
    rw [hsum,abs_mul] at htotal
    norm_num at htotal
    linarith only [htotal,hc]
  obtain ⟨δ,w,hδ,hw,hwsum,hwbound⟩ := exists_panel_total_correction k m t ℓ hlo hhi hℓ z hzcap
  have hwsum' : (∑ i, w i) = ∑ i, u i := hwsum.trans hsum.symm
  have hmean : ∀ i, |(w i : ℝ)-(∑ a, (u a : ℝ))/t| ≤ (k : ℝ)+m := by
    intro i
    have hs : (∑ a, (u a : ℝ)) = 2*(z : ℝ) := by exact_mod_cast hsum
    rw [hs]
    exact hwbound i
  obtain ⟨hzero,hresbound⟩ := panel_residual_three_mul_bound t ht u w hwsum' (M : ℝ) ((k : ℝ)+m)
    (fun i => by exact_mod_cast hu i) hmean (by exact_mod_cast hpairs)
  obtain ⟨a,ha,haeq⟩ := htransfer (fun i => u i-w i) hzero hresbound
  refine ⟨δ,a,hδ,ha,?_⟩
  intro i
  rw [← hw i,← haeq i]
  ring
end BinaryAdjacencyRank
