module
public import BinaryAdjacencyRank.UniformSlicedSphereGap
public import BinaryAdjacencyRank.UniformSphereCoordinates
public import BinaryAdjacencyRank.ConditionalCharacterError
public import BinaryAdjacencyRank.CoordinateMaskShift
public import BinaryAdjacencyRank.SphereParityShift
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Coordinate means in the actual uniform affine weight-sphere slice are
close to k/n, with an explicit dual-distance Fourier error. -/
theorem central_sliced_sphere_coordinate_mean {I : Type*} [Fintype I] [DecidableEq I]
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
        Real.exp (-Real.log (8 / 5 : ℝ) * (D-1 : ℕ))) ≤ 1)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2)) (j : I) :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧
      |(∑ x ∈ A, if x j = 1 then (1 : ℝ) else 0) / (A.card : ℝ) - (k : ℝ) / Fintype.card I| ≤
      (2 : ℝ) ^ Module.finrank (ZMod 2) K *
        ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
          Real.exp (-Real.log (8 / 5 : ℝ) * (D-1 : ℕ))) := by
  classical
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  let μ : (I → ZMod 2) → ℝ := fun x => if x ∈ B then 1 / (B.card : ℝ) else 0
  letI : Fintype (Module.Dual (ZMod 2) (I → ZMod 2)) := Fintype.ofEquiv (I → ZMod 2) e.toEquiv
  let C := K.map e.toLinearMap
  letI : Fintype C := Fintype.ofFinite C
  let δ := (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
    Real.exp (-Real.log (8 / 5 : ℝ) * (D-1 : ℕ))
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
  let A := B.filter (fun x => x-u ∈ C.dualCoannihilator)
  let θ := e (Pi.single (M := fun _ : I => ZMod 2) j 1)
  have htail (w : I → ZMod 2)
      (hw : D-1 ≤ min (Finset.univ.filter (fun i => w i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card)) :
      |∑ x, μ x * binarySign (e w x)| ≤ δ := by
    rw [hhat w]
    have hb := central_weight_sphere_fourier_decay w k hn hlo hhi
    have hdR : ((D-1 : ℕ) : ℝ) ≤ (min (Finset.univ.filter (fun i => w i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card) : ℕ) := by exact_mod_cast hw
    have hc : 0 ≤ Real.log (8/5 : ℝ) := Real.log_nonneg (by norm_num)
    have hdec := mul_le_mul_of_nonneg_left hdR hc
    apply hb.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hdec]))
    positivity
  have hword (L : C) (hL : L ≠ 0) (hLη : L ≠ η) :
      ∃ w, w ∈ K ∧ L.val = e w ∧ w ≠ 0 ∧ w ≠ (fun _ => 1) := by
    obtain ⟨w,hwK,hw⟩ := Submodule.mem_map.mp L.property
    refine ⟨w,hwK,hw.symm,?_,?_⟩
    · intro h
      apply hL
      apply Subtype.ext
      change L.val = 0
      rw [← hw,h,map_zero]
    · intro h
      apply hLη
      apply Subtype.ext
      change L.val = e (fun _ => 1)
      rw [← hw,h]
      rfl
  have hbase (L : C) (hL : L ≠ 0) (hLη : L ≠ η) :
      |∑ x, μ x * binarySign (L.val x)| ≤ δ := by
    obtain ⟨w,hwK,hw,hw₀,hw₁⟩ := hword L hL hLη
    rw [hw]
    exact htail w ((Nat.sub_le D 1).trans (hdistance w hwK hw₀ hw₁))
  have hshift (L : C) (hL : L ≠ 0) (hLη : L ≠ η) :
      |∑ x, μ x * binarySign ((θ+L.val) x)| ≤ δ := by
    obtain ⟨w,hwK,hw,hw₀,hw₁⟩ := hword L hL hLη
    rw [hw]
    have heq : θ + e w = e (w+Pi.single (M := fun _ : I => ZMod 2) j 1) := by
      dsimp only [θ]
      rw [map_add,add_comm]
    rw [heq]
    exact htail _ (coordinate_shift_min_weight w j D (hdistance w hwK hw₀ hw₁))
  have hpair : binarySign (η.val u) * (∑ x, μ x * binarySign ((θ+η.val) x)) =
      ∑ x, μ x * binarySign (θ x) :=
    sphere_parity_shifted_character_pair μ k hsupport _ θ
      (fun x => by simpa only [one_mul] using he (fun _ => 1) x) u hu
  have hμ (x : I → ZMod 2) : 0 ≤ μ x := by dsimp only [μ]; split_ifs <;> positivity
  have hbudgetC : (Fintype.card C : ℝ) * δ ≤ 1 := by rw [hcard]; exact hbudget
  obtain ⟨hZpos,herr⟩ := affine_coset_character_mean_error C μ hμ hmass u η hη hparity θ hpair δ hδ hbudgetC hbase hshift
  let Z := ∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0
  let N := ∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0
  let M := ∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x * (if x j = 1 then (1 : ℝ) else 0) else 0
  have hθ (x : I → ZMod 2) : θ x = x j := coefficient_coordinate_eval e he j x
  have hV : (∑ x, μ x * binarySign (θ x)) = 1-2*(k : ℝ)/Fintype.card I := by
    simp_rw [hθ]
    exact uniform_word_sphere_coordinate_character k hkn j
  have hN : N = Z-2*M := by
    have ht (x : I → ZMod 2) :
        (if x-u ∈ C.dualCoannihilator then μ x * binarySign (θ x) else 0) =
        (if x-u ∈ C.dualCoannihilator then μ x else 0) -
          2*(if x-u ∈ C.dualCoannihilator then μ x * (if x j = 1 then (1 : ℝ) else 0) else 0) := by
      rw [hθ,binary_sign_indicator_identity]
      split_ifs <;> ring
    dsimp only [N,Z,M]
    simp_rw [ht]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  have hZ : 0 < Z := hZpos
  have hratio : N/Z = 1-2*(M/Z) := by
    rw [hN,sub_div,div_self hZ.ne']
    ring
  have hmean : |M/Z-(k : ℝ)/Fintype.card I| ≤ (Fintype.card C : ℝ)*δ := by
    change |N/Z-(∑ x, μ x * binarySign (θ x))| ≤ _ at herr
    rw [hV,hratio] at herr
    have heq : (1-2*(M/Z))-(1-2*(k : ℝ)/Fintype.card I) =
        (-2)*(M/Z-(k : ℝ)/Fintype.card I) := by ring
    rw [heq,abs_mul] at herr
    norm_num at herr
    linarith only [herr]
  have hApos : A.Nonempty := by
    by_contra h
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := uniform_bank_event_mass B (fun x => x-u ∈ C.dualCoannihilator)
    change Z = (A.card : ℝ) / B.card at hh
    rw [hz,Finset.card_empty,Nat.cast_zero,zero_div] at hh
    exact hZ.ne' hh
  have hid := uniform_bank_conditioned_event_average B (fun x => x-u ∈ C.dualCoannihilator)
    (fun x => if x j = 1 then (1 : ℝ) else 0)
  change M/Z = (∑ x ∈ A, if x j = 1 then (1 : ℝ) else 0) / (A.card : ℝ) at hid
  rw [hid,hcard] at hmean
  exact ⟨hApos,hmean⟩
end BinaryAdjacencyRank
