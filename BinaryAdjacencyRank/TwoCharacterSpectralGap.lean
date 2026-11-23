module
public import BinaryAdjacencyRank.TwoCharacterCosetMass
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- At most two large character terms leave only their joint magnitude
and the exact cardinal cost of all remaining terms. -/
theorem finite_two_large_terms_bound {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → ℝ) (a b : Λ) (hab : a ≠ b) (M δ : ℝ)
    (hmain : |F a + F b| ≤ M) (hrest : ∀ x, x ≠ a → x ≠ b → |F x| ≤ δ) :
    |∑ x : Λ, F x| ≤ M + ((Fintype.card Λ - 2 : ℕ) : ℝ) * δ := by
  classical
  let S := ((Finset.univ : Finset Λ).erase a).erase b
  have h₁ := Finset.sum_erase_add (Finset.univ : Finset Λ) F (Finset.mem_univ a)
  have h₂ := Finset.sum_erase_add ((Finset.univ : Finset Λ).erase a) F
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have he : (∑ x : Λ, F x) = (F a + F b) + ∑ x ∈ S, F x := by dsimp only [S]; linarith only [h₁,h₂]
  have hc : S.card = Fintype.card Λ - 2 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
    omega
  have hsum : |∑ x ∈ S, F x| ≤ ((Fintype.card Λ - 2 : ℕ) : ℝ) * δ := by
    calc
      _ ≤ ∑ x ∈ S, |F x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ S, δ := by
        apply Finset.sum_le_sum
        intro x hx
        exact hrest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hc]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add hmain hsum)

/-- The two parity main terms and a single possible close complementary
pair give a uniform gap on the affine sliced law, with its actual positive
normalizing mass included. -/
theorem affine_coset_two_character_spectral_gap {V : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (C : Submodule (ZMod 2) (Module.Dual (ZMod 2) V)) [Fintype C]
    (μ : V → ℝ) (hmass : ∑ x, μ x = 1) (u : V) (η : C) (hη : η ≠ 0)
    (hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1)
    (δ : ℝ) (hδ : 0 ≤ δ) (hbudget : (Fintype.card C : ℝ) * δ ≤ 1/8)
    (hbase : ∀ L : C, L ≠ 0 → L ≠ η → |∑ x, μ x * binarySign (L.val x)| ≤ δ)
    (θ : Module.Dual (ZMod 2) V) (a b : C) (hab : a ≠ b)
    (ha : |∑ x, μ x * binarySign ((θ+a.val) x)| ≤ 5/8)
    (hb : |∑ x, μ x * binarySign ((θ+b.val) x)| ≤ 5/8)
    (hrest : ∀ L : C, L ≠ a → L ≠ b → |∑ x, μ x * binarySign ((θ+L.val) x)| ≤ δ) :
    0 < (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) /
      (∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0)| ≤ 13/16 := by
  classical
  let Z := ∑ x : V, if x-u ∈ C.dualCoannihilator then μ x else 0
  let N := ∑ x : V, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0
  let s : ℝ := Fintype.card C
  have hs : 0 < s := by dsimp [s]; exact_mod_cast Fintype.card_pos
  have hc : ((Fintype.card C - 2 : ℕ) : ℝ) * δ ≤ 1/8 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (Fintype.card C) 2) hδ).trans hbudget
  have hmasserr := affine_coset_mass_two_character_error C μ hmass u η hη hparity δ hbase
  have hZ : 15/8 ≤ s * Z := by
    have hh := (abs_le.mp hmasserr).1
    dsimp only [s,Z]
    linarith only [hh,hc]
  have hZpos : 0 < Z := by
    by_contra h
    have hh := mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt h)
    linarith only [hh,hZ]
  let F : C → ℝ := fun L => binarySign (L.val u) * (∑ x, μ x * binarySign ((θ+L.val) x))
  have hnum := finite_two_large_terms_bound F a b hab (5/4) δ (by
    have haa : |F a| ≤ 5/8 := by simpa only [F,abs_mul,binarySign_abs,one_mul] using ha
    have hbb : |F b| ≤ 5/8 := by simpa only [F,abs_mul,binarySign_abs,one_mul] using hb
    exact (abs_add_le _ _).trans (by linarith only [haa,hbb])) (by
      intro L hLa hLb
      simpa only [F,abs_mul,binarySign_abs,one_mul] using hrest L hLa hLb)
  have he := affine_dual_coset_character_expansion C μ u θ
  have hN : s * |N| ≤ 11/8 := by
    change s * N = ∑ L : C, F L at he
    rw [← he,abs_mul,abs_of_pos hs] at hnum
    linarith only [hnum,hc]
  refine ⟨hZpos,?_⟩
  change |N/Z| ≤ _
  rw [abs_div,abs_of_pos hZpos]
  apply (div_le_iff₀ hZpos).mpr
  apply (mul_le_mul_iff_right₀ hs).mp
  nlinarith only [hN,hZ]
end BinaryAdjacencyRank
