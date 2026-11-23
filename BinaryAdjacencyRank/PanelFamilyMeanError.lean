module
public import BinaryAdjacencyRank.PanelIncidenceTotals
public import BinaryAdjacencyRank.PanelLoadErrors
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual balanced panel neighborhoods control each controller's
baseline load around the same panel mean used by target calibration. -/
theorem panel_family_controller_mean_error {J I : Type*}
    [Fintype J] [Fintype I] [DecidableEq I]
    (p q : J → ℕ) (C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset I)
    (hCp : ∀ j a, (C j (.inl a)).card=q j) (hCq : ∀ j a, (C j (.inr a)).card=p j)
    (ℓ : J → I → ℤ)
    (hℓ : ∀ j i, ℓ j i=∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0)
    (hbal : ∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/Fintype.card I| ≤ 1) :
    ∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/Fintype.card I| ≤ (Fintype.card J:ℝ) := by
  have htotal (j : J) : (∑ i, (ℓ j i:ℝ))=2*(p j:ℝ)*q j := by
    have hh := panel_controller_incidence_total (p j) (q j) (C j) (hCp j) (hCq j)
    have hh' : (∑ i, ℓ j i)=2*(p j:ℤ)*q j := by simpa only [hℓ] using hh
    exact_mod_cast hh'
  intro i
  have hh := panel_switch_load_discrepancy (fun _ : J => (1:ℤ)) (fun _ => by norm_num)
    ℓ (fun j => (∑ a, (ℓ j a:ℝ))/Fintype.card I) hbal i
  simp only [Int.cast_one,one_mul] at hh
  simp_rw [htotal] at hh
  rwa [← Finset.sum_div] at hh
end BinaryAdjacencyRank
