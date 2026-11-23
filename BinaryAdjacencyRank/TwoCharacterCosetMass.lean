module
public import BinaryAdjacencyRank.DualCosetFourier
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Isolate two exact main terms in a finite character expansion and bound
all remaining terms with their exact cardinality. -/
theorem finite_two_main_terms_error {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → ℝ) (a b : Λ) (hab : a ≠ b) (ha : F a = 1) (hb : F b = 1)
    (δ : ℝ) (hrest : ∀ x, x ≠ a → x ≠ b → |F x| ≤ δ) :
    |(∑ x : Λ, F x) - 2| ≤ ((Fintype.card Λ - 2 : ℕ) : ℝ) * δ := by
  classical
  let S := ((Finset.univ : Finset Λ).erase a).erase b
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset Λ) F (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add ((Finset.univ : Finset Λ).erase a) F
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have he : (∑ x : Λ, F x) - 2 = ∑ x ∈ S, F x := by dsimp only [S]; linarith only [h₁,h₂,ha,hb]
  have hc : S.card = Fintype.card Λ - 2 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  rw [he]
  calc
    _ ≤ ∑ x ∈ S, |F x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, δ := by
      apply Finset.sum_le_sum
      intro x hx
      exact hrest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]

/-- The zero and parity characters give the exact factor two in the
uniform sphere's affine-code-coset mass. -/
theorem affine_coset_mass_two_character_error {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hmass : ∑ x, μ x = 1) (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (δ : ℝ) (hrest : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ) :
    |(Fintype.card C : ℝ) * (∑ x : V, if x - u ∈ C.dualCoannihilator then μ x else 0) - 2| ≤
      ((Fintype.card C - 2 : ℕ) : ℝ) * δ := by
  classical
  let F : C → ℝ := fun L => binarySign (L.val u) * (∑ x, μ x * binarySign (L.val x))
  have hzero : F 0 = 1 := by simp [F, binarySign, hmass]
  have he := affine_dual_coset_character_expansion C μ u 0
  have he' : (Fintype.card C : ℝ) *
      (∑ x : V, if x - u ∈ C.dualCoannihilator then μ x else 0) = ∑ L : C, F L := by
    simpa only [LinearMap.zero_apply, show binarySign (0 : ZMod 2) = 1 from rfl, mul_one, zero_add, F] using he
  rw [he']
  apply finite_two_main_terms_error F 0 η (Ne.symm hη) hzero hparity δ
  intro L hL hLη
  simpa only [F, abs_mul, binarySign_abs, one_mul] using hrest L hL hLη
end BinaryAdjacencyRank
