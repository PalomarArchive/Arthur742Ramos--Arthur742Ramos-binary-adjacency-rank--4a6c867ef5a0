module
public import BinaryAdjacencyRank.RowTestCosetCounting
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Every actual row-space character has a chosen row-test representative
and a majority-defect classification, with the exact binary character counts
required by the source Fourier atom comparison. -/
theorem exists_row_majority_character_classification {I E : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I]
    [AddCommGroup E] [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)]
    [Fintype (Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)))]
    (T : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype T] :
    ∃ (repr : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) → I → Module.Dual (ZMod 2) E)
      (level : Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E)) → Fin (Fintype.card I+1)),
      (∀ L, rowTestMap (repr L) = L) ∧
      (∀ L, (level L).val = Fintype.card I → ∀ v,
        (Finset.univ.filter (fun i => repr L i-v ∈ T)).card ≤ Fintype.card I/2) ∧
      (∀ L, (level L).val < Fintype.card I → ∃ v,
        Fintype.card I/2 < (Finset.univ.filter (fun i => repr L i-v ∈ T)).card ∧
        (Finset.univ.filter (fun i => repr L i-v ∉ T)).card = (level L).val) ∧
      ((Finset.univ.filter (fun L => level L = 0)).card ≤
        2^(Module.finrank (ZMod 2) T*(Fintype.card I-1))) ∧
      ∀ j : Fin (Fintype.card I),
        (Finset.univ.filter (fun L => level L = j.succ)).card ≤
          (Fintype.card I).choose (j.val+1)*
            2^(Module.finrank (ZMod 2) T*(Fintype.card I-1)+Module.finrank (ZMod 2) E*(j.val+1)) := by
  classical
  let ell := Fintype.card I
  let Char := Module.Dual (ZMod 2) (sumZeroRowSpace (I := I) (E := E))
  choose repr hrepr using (rowTestMap_surjective (I := I) (E := E))
  let inside : Char → Module.Dual (ZMod 2) E → Finset I :=
    fun L v => Finset.univ.filter (fun i => repr L i-v ∈ T)
  let outside : Char → Module.Dual (ZMod 2) E → Finset I :=
    fun L v => Finset.univ.filter (fun i => repr L i-v ∉ T)
  let Major : Char → Prop := fun L => ∃ v, ell/2 < (inside L v).card
  have hpartition (L : Char) (v : Module.Dual (ZMod 2) E) :
      (inside L v).card+(outside L v).card = ell := by
    exact (Finset.univ : Finset I).card_filter_add_card_filter_not (fun i => repr L i-v ∈ T)
  have hmajorpositive (L : Char) (h : Major L) :
      ell-(inside L (h.choose)).card < ell := by
    have hh := h.choose_spec
    have hp := hpartition L h.choose
    omega
  let level : Char → Fin (ell+1) := fun L =>
    if h : Major L then ⟨ell-(inside L (h.choose)).card,Nat.lt_succ_of_le (Nat.sub_le _ _)⟩
    else ⟨ell,Nat.lt_succ_self _⟩
  have hlevel_major (L : Char) (h : Major L) :
      (level L).val = ell-(inside L (h.choose)).card := by dsimp only [level]; rw [dif_pos h]
  have hlevel_none (L : Char) (h : ¬Major L) : (level L).val = ell := by dsimp only [level]; rw [dif_neg h]
  have hnone (L : Char) (hL : (level L).val = ell) (v : Module.Dual (ZMod 2) E) :
      (inside L v).card ≤ ell/2 := by
    by_contra hv
    have hm : Major L := ⟨v,by omega⟩
    have hl := hlevel_major L hm
    have hh := hmajorpositive L hm
    omega
  have hmajor (L : Char) (hL : (level L).val < ell) :
      ∃ v, ell/2 < (inside L v).card ∧ (outside L v).card = (level L).val := by
    have hm : Major L := by
      by_contra h
      have hh := hlevel_none L h
      omega
    refine ⟨hm.choose,hm.choose_spec,?_⟩
    have hh := hpartition L (hm.choose)
    rw [hlevel_major L hm]
    omega
  have hcount (b : ℕ) (hb : b < ell) :
      (Finset.univ.filter (fun L : Char => (level L).val = b)).card ≤
        ell.choose b*2^(Module.finrank (ZMod 2) T*(ell-1)+Module.finrank (ZMod 2) E*b) := by
    have hsub : (Finset.univ.filter (fun L : Char => (level L).val = b)) ⊆
        ((Finset.univ.filter (fun ψ : I → Module.Dual (ZMod 2) E =>
          ∃ J : Finset I, J.card = b ∧ ∃ v : Module.Dual (ZMod 2) E,
            ∀ i ∉ J, ψ i-v ∈ T)).image (rowTestMap (I := I) (E := E))) := by
      intro L hL
      have hl := (Finset.mem_filter.mp hL).2
      obtain ⟨v,hv,hcard⟩ := hmajor L (by omega)
      refine Finset.mem_image.mpr ⟨repr L,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hrepr L⟩
      refine ⟨outside L v,by omega,v,?_⟩
      intro i hi
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    exact (Finset.card_le_card hsub).trans (row_test_majority_binary_count T b hb)
  have hell : 0 < ell := Fintype.card_pos
  have hzero : (Finset.univ.filter (fun L : Char => level L = 0)).card ≤
      2^(Module.finrank (ZMod 2) T*(ell-1)) := by
    have hh := hcount 0 hell
    simpa only [Fin.ext_iff,Fin.val_zero,Nat.choose_zero_right,zero_mul,mul_zero,add_zero,one_mul] using hh
  have hChar : Fintype.card Char = 2^((ell-1)*Module.finrank (ZMod 2) E) := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Subspace.dual_finrank_eq,sumZeroRowSpace_finrank]
  have hpositive (j : Fin ell) :
      (Finset.univ.filter (fun L : Char => level L = j.succ)).card ≤
        ell.choose (j.val+1)*2^(Module.finrank (ZMod 2) T*(ell-1)+Module.finrank (ZMod 2) E*(j.val+1)) := by
    by_cases hb : j.val+1 < ell
    · have hh := hcount (j.val+1) hb
      simpa only [Fin.ext_iff,Fin.val_succ] using hh
    · have hbeq : j.val+1 = ell := by omega
      rw [hbeq,Nat.choose_self,one_mul]
      have hm := Nat.mul_le_mul_left (Module.finrank (ZMod 2) E) (Nat.sub_le ell 1)
      calc
        _ ≤ Fintype.card Char := by exact (Finset.card_filter_le _ _).trans_eq (Finset.card_univ)
        _ = _ := hChar
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num)
          (by nlinarith only [hm,Nat.zero_le (Module.finrank (ZMod 2) T*(ell-1))])
  exact ⟨repr,level,hrepr,hnone,hmajor,hzero,hpositive⟩
end BinaryAdjacencyRank
