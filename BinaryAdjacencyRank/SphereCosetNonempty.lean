module
public import BinaryAdjacencyRank.TwoCharacterCosetMass
public import BinaryAdjacencyRank.SphereParity
public import BinaryAdjacencyRank.WeightSphereFourier
public import BinaryAdjacencyRank.CoefficientDuality
public import BinaryAdjacencyRank.UniformBankAtoms
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Exact physical uniform-bank averages of arbitrary real observables. -/
theorem uniform_bank_weighted_average {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (B : Finset Ω) (f : Ω → ℝ) :
    (∑ x : Ω, (if x ∈ B then (1 / (B.card : ℝ)) else 0) * f x) =
      (∑ x ∈ B, f x) / B.card := by
  classical
  have he (x : Ω) : (if x ∈ B then (1 / (B.card : ℝ)) else 0) * f x =
      if x ∈ B then f x / B.card else 0 := by
    by_cases hx : x ∈ B <;> simp [hx, div_eq_mul_inv, mul_comm]
  simp_rw [he]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact (Finset.sum_div ..).symm

/-- A parity-compatible affine code coset meets the requested central
weight sphere under the explicit dual-distance/entropy budget. -/
theorem central_weight_affine_code_coset_nonempty {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * D)) ≤ 1)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2)) :
    ∃ x : I → ZMod 2, (Finset.univ.filter (fun i => x i = 1)).card = k ∧
      ∀ v ∈ K, (∑ i, v i * x i) = ∑ i, v i * u i := by
  classical
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  let μ : (I → ZMod 2) → ℝ := fun x => if x ∈ B then 1 / (B.card : ℝ) else 0
  letI : Fintype (Module.Dual (ZMod 2) (I → ZMod 2)) := Fintype.ofEquiv (I → ZMod 2) e.toEquiv
  let C := K.map e.toLinearMap
  letI : Fintype C := Fintype.ofFinite C
  let δ := (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
    Real.exp (-Real.log (8 / 5 : ℝ) * D)
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hnR : (2 : ℝ) ≤ Fintype.card I := by exact_mod_cast hn
  have hkn : k ≤ Fintype.card I := by
    exact_mod_cast (show (k : ℝ) ≤ Fintype.card I by linarith only [hhi,hnR])
  have hB : B.Nonempty := by
    apply Finset.card_pos.mp
    dsimp only [B]
    rw [binary_word_sphere_card]
    exact Nat.choose_pos hkn
  have hmass : ∑ x, μ x = 1 := uniform_bank_mass B hB
  have hsupport (x : I → ZMod 2) (hx : μ x ≠ 0) :
      (Finset.univ.filter (fun i => x i = 1)).card = k := by
    have hxB : x ∈ B := by by_contra h; exact hx (if_neg h)
    exact (Finset.mem_filter.mp hxB).2
  have hhat (v : I → ZMod 2) : (∑ x, μ x * binarySign (e v x)) =
      (∑ x ∈ B, binarySign (∑ i, v i * x i)) / ((Fintype.card I).choose k : ℝ) := by
    rw [uniform_bank_weighted_average]
    dsimp only [B]
    rw [binary_word_sphere_card]
    simp_rw [he]
  have hdim : Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) K :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective K).finrank_eq.symm
  have hcard : (Fintype.card C : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) K := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hdim, Nat.cast_pow, Nat.cast_ofNat]
  let η : C := ⟨e (fun _ => 1), Submodule.mem_map.mpr ⟨_,hones,rfl⟩⟩
  have hη : η ≠ 0 := by
    intro h
    have he0 : e (fun _ : I => (1 : ZMod 2)) = 0 := congrArg Subtype.val h
    have h1 : (fun _ : I => (1 : ZMod 2)) = 0 := e.injective (he0.trans e.map_zero.symm)
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have hi := congrFun h1 i
    exact one_ne_zero hi
  have hparity : binarySign (η.val u) * (∑ x, μ x * binarySign (η.val x)) = 1 := by
    exact sphere_parity_character_main_term μ hmass k hsupport (e (fun _ => 1))
      (fun x => by simpa only [one_mul] using he (fun _ => 1) x) u hu
  have hrest (L : C) (hL : L ≠ 0) (hLη : L ≠ η) :
      |∑ x, μ x * binarySign (L.val x)| ≤ δ := by
    obtain ⟨v,hvK,hv⟩ := Submodule.mem_map.mp L.property
    have hv₀ : v ≠ 0 := by
      intro h
      apply hL
      apply Subtype.ext
      change L.val = 0
      rw [← hv,h,map_zero]
    have hv₁ : v ≠ (fun _ => 1) := by
      intro h
      apply hLη
      apply Subtype.ext
      change L.val = e (fun _ => 1)
      rw [← hv,h]
      rfl
    rw [← hv]
    change |∑ x, μ x * binarySign (e v x)| ≤ δ
    rw [hhat v]
    have hb := central_weight_sphere_fourier_decay v k hn hlo hhi
    have hd := hdistance v hvK hv₀ hv₁
    have hdR : (D : ℝ) ≤ (min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card) : ℕ) := by exact_mod_cast hd
    have hc : 0 ≤ Real.log (8 / 5 : ℝ) := Real.log_nonneg (by norm_num)
    have hdec := mul_le_mul_of_nonneg_left hdR hc
    apply hb.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hdec]))
    positivity
  have herr := affine_coset_mass_two_character_error C μ hmass u η hη hparity δ hrest
  have hcost : ((Fintype.card C - 2 : ℕ) : ℝ) * δ ≤ 1 := by
    have hcR : ((Fintype.card C - 2 : ℕ) : ℝ) ≤ Fintype.card C := by exact_mod_cast Nat.sub_le (Fintype.card C) 2
    exact (mul_le_mul_of_nonneg_right hcR hδ).trans (by rw [hcard]; exact hbudget)
  have hmasspos : 0 < ∑ x : I → ZMod 2, if x - u ∈ C.dualCoannihilator then μ x else 0 := by
    have hh := (abs_le.mp herr).1
    have hleft : 1 ≤ (Fintype.card C : ℝ) *
        (∑ x : I → ZMod 2, if x - u ∈ C.dualCoannihilator then μ x else 0) := by linarith only [hh,hcost]
    by_contra h
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ Fintype.card C by positivity) (le_of_not_gt h)
    linarith only [hleft,hnonpos]
  have hex : ∃ x : I → ZMod 2, 0 < (if x - u ∈ C.dualCoannihilator then μ x else 0) := by
    by_contra h
    push_neg at h
    exact not_le_of_gt hmasspos (Finset.sum_nonpos (fun x _ => h x))
  obtain ⟨x,hx⟩ := hex
  have hxC : x - u ∈ C.dualCoannihilator := by
    by_contra h
    simp only [h,ite_false] at hx
    exact (lt_irrefl 0 hx)
  have hxμ : μ x ≠ 0 := by simpa only [if_pos hxC] using hx.ne'
  refine ⟨x,hsupport x hxμ,?_⟩
  intro v hv
  have hh := (Submodule.mem_dualCoannihilator (x-u)).mp hxC (e v)
    (Submodule.mem_map.mpr ⟨v,hv,rfl⟩)
  rw [map_sub,sub_eq_zero] at hh
  simpa only [he] using hh
end BinaryAdjacencyRank
