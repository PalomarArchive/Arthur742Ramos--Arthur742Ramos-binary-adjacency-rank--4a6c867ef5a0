module
public import BinaryAdjacencyRank.SphereCosetNonempty
public import BinaryAdjacencyRank.CloseMaskCosetPair
public import BinaryAdjacencyRank.TwoCharacterSpectralGap
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual uniform weight-sphere law, conditioned on a compatible affine
code coset, has a uniform spectral gap for every nontrivial code character. -/
theorem central_sliced_sphere_spectral_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    (v : I → ZMod 2) (hvK : v ∉ K) :
    let B := Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)
    let μ := fun x : I → ZMod 2 => if x ∈ B then 1 / (B.card : ℝ) else 0
    let C := K.map e.toLinearMap
    0 < (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0) ∧
    |(∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x * binarySign (e v x) else 0) /
      (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0)| ≤ 13/16 := by
  classical
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  let μ : (I → ZMod 2) → ℝ := fun x => if x ∈ B then 1 / (B.card : ℝ) else 0
  letI : Fintype (Module.Dual (ZMod 2) (I → ZMod 2)) := Fintype.ofEquiv (I → ZMod 2) e.toEquiv
  let C := K.map e.toLinearMap
  letI : Fintype C := Fintype.ofFinite C
  let δ := (Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
    Real.exp (-Real.log (8 / 5 : ℝ) * R)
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
  have hbudgetC : (Fintype.card C : ℝ) * δ ≤ 1/8 := by rw [hcard]; exact hbudget
  have hdecay (w : I → ZMod 2)
      (hw : R ≤ min (Finset.univ.filter (fun i => w i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card)) :
      |∑ x, μ x * binarySign (e w x)| ≤ δ := by
    rw [hhat w]
    have hb := central_weight_sphere_fourier_decay w k hn hlo hhi
    have hdR : (R : ℝ) ≤ (min (Finset.univ.filter (fun i => w i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card) : ℕ) := by exact_mod_cast hw
    have hc : 0 ≤ Real.log (8 / 5 : ℝ) := Real.log_nonneg (by norm_num)
    have hdec := mul_le_mul_of_nonneg_left hdR hc
    apply hb.trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [hdec]))
    positivity
  have hbase (L : C) (hL : L ≠ 0) (hLη : L ≠ η) :
      |∑ x, μ x * binarySign (L.val x)| ≤ δ := by
    obtain ⟨w,hwK,hw⟩ := Submodule.mem_map.mp L.property
    have hw₀ : w ≠ 0 := by
      intro h
      apply hL
      apply Subtype.ext
      change L.val = 0
      rw [← hw,h,map_zero]
    have hw₁ : w ≠ (fun _ => 1) := by
      intro h
      apply hLη
      apply Subtype.ext
      change L.val = e (fun _ => 1)
      rw [← hw,h]
      rfl
    rw [← hw]
    change |∑ x, μ x * binarySign (e w x)| ≤ δ
    exact hdecay w (le_trans (by omega : R ≤ D) (hdistance w hwK hw₀ hw₁))
  have hgap (b : I → ZMod 2) (hb : b ∈ K) :
      |∑ x, μ x * binarySign (e (v+b) x)| ≤ 5/8 := by
    have hw₀ : v+b ≠ 0 := by
      intro h
      have hh := congrArg (fun a : I → ZMod 2 => a + b) h
      have heq : v = b := by simpa only [add_assoc,ZModModule.add_self,add_zero,zero_add] using hh
      exact hvK (heq ▸ hb)
    have hw₁ : v+b ≠ (fun _ => 1) := by
      intro h
      have hh := congrArg (fun a : I → ZMod 2 => a + b) h
      have heq : v = b + (fun _ => 1) := by
        have hh' : v = (fun _ => 1) + b := by
          simpa only [add_assoc,ZModModule.add_self,add_zero] using hh
        exact hh'.trans (add_comm _ _)
      rw [heq] at hvK
      exact hvK (K.add_mem hb hones)
    obtain ⟨i,j,hij,hi,hj⟩ := exists_nonconstant_mask_cross_coordinates (v+b) hw₀ hw₁
    rw [hhat]
    exact central_word_sphere_mask_gap (v+b) i j hij hi hj k hn hlo hhi
  obtain ⟨a,ha,hfar⟩ := exists_close_code_coset_pair K hones D R
    (fun c hc hc₀ hc₁ => (hdistance c hc hc₀ hc₁).trans (min_le_left _ _)) hRD hRn v
  let aC : C := ⟨e a,Submodule.mem_map.mpr ⟨a,ha,rfl⟩⟩
  let bC : C := ⟨e (a+(fun _ => 1)),Submodule.mem_map.mpr ⟨_,K.add_mem ha hones,rfl⟩⟩
  have hab : aC ≠ bC := by
    intro h
    have heq : a = a+(fun _ => 1) := e.injective (congrArg Subtype.val h)
    have hz : (fun _ : I => (1 : ZMod 2)) = 0 := (add_eq_left).mp heq.symm
    obtain ⟨i⟩ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    exact one_ne_zero (congrFun hz i)
  have hjoin (b : I → ZMod 2) : e v + e b = e (v+b) := (e.map_add v b).symm
  apply affine_coset_two_character_spectral_gap C μ hmass u η hη hparity δ hδ hbudgetC hbase
    (e v) aC bC hab
  · change |∑ x, μ x * binarySign ((e v+e a) x)| ≤ _
    rw [hjoin]
    exact hgap a ha
  · change |∑ x, μ x * binarySign ((e v+e (a+(fun _ => 1))) x)| ≤ _
    rw [hjoin]
    exact hgap _ (K.add_mem ha hones)
  · intro L hLa hLb
    obtain ⟨b,hbK,hb⟩ := Submodule.mem_map.mp L.property
    have hba : b ≠ a := by
      intro h
      apply hLa
      apply Subtype.ext
      change L.val = e a
      rw [← hb,h]
      rfl
    have hbcomp : b ≠ a+(fun _ => 1) := by
      intro h
      apply hLb
      apply Subtype.ext
      change L.val = e (a+(fun _ => 1))
      rw [← hb,h]
      rfl
    rw [← hb]
    change |∑ x, μ x * binarySign ((e v+e b) x)| ≤ _
    rw [hjoin]
    exact hdecay (v+b) (hfar b hbK hba hbcomp).le
end BinaryAdjacencyRank
