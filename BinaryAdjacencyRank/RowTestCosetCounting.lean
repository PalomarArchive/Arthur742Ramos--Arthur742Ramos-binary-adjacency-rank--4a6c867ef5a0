module

public import BinaryAdjacencyRank.RowCharacterQuotient
public import Mathlib.Data.Fintype.BigOperators

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Count character tests whose rows outside a fixed exceptional set lie
in one coset of T. Normalizing by one of those rows removes the unknown
coset and its remaining common translation, giving the source exponent ell-1. -/
theorem row_test_common_coset_count {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (J : Finset I) (hJ : J.card < Fintype.card I) :
    ((Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ v : Module.Dual (ZMod 2) E, ∀ i ∉ J, ψ i - v ∈ T)).image
        (rowTestMap (I := I) (E := E))).card ≤
      (Fintype.card T) ^ (Fintype.card I - 1) * (Fintype.card (Module.Dual (ZMod 2) E)) ^ J.card := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : I, i₀ ∉ J := by
    by_contra h
    push Not at h
    have hh : Finset.univ ⊆ J := fun i _ => h i
    have hc := Finset.card_le_card hh
    simp only [Finset.card_univ] at hc
    omega
  let t : Finset (Module.Dual (ZMod 2) E) := Finset.univ.image (Subtype.val : T → _)
  have ht : ∀ x : Module.Dual (ZMod 2) E, x ∈ t ↔ x ∈ T := by
    intro x
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have htcard : t.card = Fintype.card T := by
    simp only [t, Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  let C := Fintype.piFinset (fun i : I =>
    if i = i₀ then {0} else if i ∈ J then Finset.univ else t)
  have hsub : (Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ v : Module.Dual (ZMod 2) E, ∀ i ∉ J, ψ i - v ∈ T)).image rowTestMap ⊆
      C.image rowTestMap := by
    intro L hL
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hψ).2
    let ψ' : I → Module.Dual (ZMod 2) E := fun i => ψ i - ψ i₀
    have hψ' : ψ' ∈ C := by
      apply Fintype.mem_piFinset.mpr
      intro i
      split_ifs with hieq hi
      · simp only [ψ', hieq, sub_self, Finset.mem_singleton]
      · exact Finset.mem_univ _
      · apply (ht _).mpr
        have hh := T.sub_mem (hv i hi) (hv i₀ hi₀)
        simpa only [sub_sub_sub_cancel_right] using hh
    refine Finset.mem_image.mpr ⟨ψ', hψ', ?_⟩
    have hconst : rowTestMap (fun _ : I => ψ i₀) = 0 := by
      apply LinearMap.mem_ker.mp
      rw [rowTestMap_ker]
      exact fun _ _ => rfl
    change rowTestMap (ψ - (fun _ : I => ψ i₀)) = rowTestMap ψ
    rw [map_sub, hconst, sub_zero]
  have hcount : C.card =
      (Fintype.card (Module.Dual (ZMod 2) E)) ^ J.card *
        (Fintype.card T) ^ (Fintype.card I - J.card - 1) := by
    rw [Fintype.card_piFinset]
    have hc (i : I) : (if i = i₀ then ({0} : Finset (Module.Dual (ZMod 2) E))
        else if i ∈ J then Finset.univ else t).card =
        if i = i₀ then 1 else
          if i ∈ J then Fintype.card (Module.Dual (ZMod 2) E) else Fintype.card T := by
      split_ifs <;> simp only [Finset.card_singleton, Finset.card_univ, htcard]
    simp_rw [hc]
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, one_mul]
    rw [Finset.prod_ite]
    have hin : ((Finset.univ : Finset I).filter (fun i => ¬ i = i₀)).filter (fun i => i ∈ J) = J := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨fun hi => hi₀ (hi ▸ h), h⟩⟩
    have hout : ((Finset.univ : Finset I).filter (fun i => ¬ i = i₀)).filter (fun i => ¬ i ∈ J) =
        (Finset.univ \ J).erase i₀ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_sdiff]
    rw [hin, hout, Finset.prod_const, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi₀⟩),
      Finset.card_sdiff_of_subset (Finset.subset_univ J), Finset.card_univ]
  have hTpos : 1 ≤ Fintype.card T := Fintype.card_pos
  calc
    _ ≤ (C.image rowTestMap).card := Finset.card_le_card hsub
    _ ≤ C.card := Finset.card_image_le
    _ = _ := hcount
    _ ≤ (Fintype.card (Module.Dual (ZMod 2) E)) ^ J.card * (Fintype.card T) ^ (Fintype.card I - 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hTpos (by omega))
    _ = _ := by ring

/-- Sum the fixed-exception-set count over its binomially many choices.
This counts represented characters after all common-row relations are removed. -/
theorem row_test_majority_count {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (b : ℕ) (hb : b < Fintype.card I) :
    ((Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ J : Finset I, J.card = b ∧ ∃ v : Module.Dual (ZMod 2) E,
        ∀ i ∉ J, ψ i - v ∈ T)).image (rowTestMap (I := I) (E := E))).card ≤
      (Fintype.card I).choose b * (Fintype.card T) ^ (Fintype.card I - 1) *
        (Fintype.card (Module.Dual (ZMod 2) E)) ^ b := by
  classical
  let Js := (Finset.univ : Finset I).powersetCard b
  let A := fun J : Finset I =>
    (Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ v : Module.Dual (ZMod 2) E, ∀ i ∉ J, ψ i - v ∈ T)).image rowTestMap
  have hsub : (Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ J : Finset I, J.card = b ∧ ∃ v : Module.Dual (ZMod 2) E,
        ∀ i ∉ J, ψ i - v ∈ T)).image rowTestMap ⊆ Js.biUnion A := by
    intro L hL
    obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hL
    obtain ⟨J, hJ, v, hv⟩ := (Finset.mem_filter.mp hψ).2
    apply Finset.mem_biUnion.mpr
    refine ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hJ⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv⟩, rfl⟩
  calc
    _ ≤ (Js.biUnion A).card := Finset.card_le_card hsub
    _ ≤ ∑ J ∈ Js, (A J).card := Finset.card_biUnion_le
    _ ≤ ∑ _J ∈ Js, (Fintype.card T) ^ (Fintype.card I - 1) *
        (Fintype.card (Module.Dual (ZMod 2) E)) ^ b := by
      apply Finset.sum_le_sum
      intro J hJ
      have hc := (Finset.mem_powersetCard.mp hJ).2
      have hh := row_test_common_coset_count T J (by omega)
      simpa only [A, hc] using hh
    _ = _ := by simp only [Finset.sum_const, smul_eq_mul, Js,
        Finset.card_powersetCard, Finset.card_univ]; ring

/-- The majority-character count in binary dimensions is the exact
2^(w(ell-1)) choose(ell,b) 2^(ab) bound used in Lemma 5. -/
theorem row_test_majority_binary_count {I E : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T]
    (b : ℕ) (hb : b < Fintype.card I) :
    ((Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
      ∃ J : Finset I, J.card = b ∧ ∃ v : Module.Dual (ZMod 2) E,
        ∀ i ∉ J, ψ i - v ∈ T)).image (rowTestMap (I := I) (E := E))).card ≤
      (Fintype.card I).choose b *
        2 ^ (Module.finrank (ZMod 2) T * (Fintype.card I - 1) + Module.finrank (ZMod 2) E * b) := by
  have hh := row_test_majority_count T b hb
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := T), ZMod.card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) E),
    ZMod.card, Subspace.dual_finrank_eq, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add] at hh
  exact hh

end BinaryAdjacencyRank
