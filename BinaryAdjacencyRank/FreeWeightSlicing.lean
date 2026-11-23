module
public import BinaryAdjacencyRank.IntrinsicSlicedSphereGap
public import BinaryAdjacencyRank.SlicedSphereCoordinateMean
public import BinaryAdjacencyRank.PhysicalBankLawExtension
public import BinaryAdjacencyRank.SumConstrainedColumnSelection
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Finite weight slicing on the free coordinates: every requested central
row weight with the reference parity is realized together with all code
traces, the reference column parity vector, and simultaneous concentrated
integer column loads. All mixing and union budgets are explicit. -/
theorem exists_free_coordinate_weight_slicing {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (e : (C → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (C → ZMod 2))
    (he : ∀ v x, e v x = ∑ l, v l*x l) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun l => v l = 1)).card
        (Fintype.card C-(Finset.univ.filter (fun l => v l = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card C)
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) K *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card C)*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (k : I → ℕ) (q : J → ℕ)
    (hk : ∀ i, (Fintype.card C : ℝ)/4 ≤ k i ∧ (k i : ℝ) ≤ 3*Fintype.card C/4)
    (hq : ∀ j, (Fintype.card C : ℝ)/4 ≤ q j ∧ (q j : ℝ) ≤ 3*Fintype.card C/4)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (k i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (q j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card C*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card C*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card C : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card C : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    ∃ x : I → C → ZMod 2, ∃ y : J → C → ZMod 2,
      (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = k i) ∧
      (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = q j) ∧
      (∀ i w, w ∈ K → (∑ l, w l*x i l) = ∑ l, w l*u i l) ∧
      (∀ j w, w ∈ K → (∑ l, w l*y j l) = ∑ l, w l*v j l) ∧
      (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ l : C,
        |((∑ i, if x i l = 1 then (1 : ℝ) else 0)+(∑ j, if y j l = 1 then (1 : ℝ) else 0))-
          ((∑ i, (k i : ℝ)/Fintype.card C)+(∑ j, (q j : ℝ)/Fintype.card C))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) K*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card C)*Real.exp (-Real.log (8/5 : ℝ)*(D-1 : ℕ)))) := by
  classical
  let W := C → ZMod 2
  let E := (K.map e.toLinearMap).dualCoannihilator
  let A : I → Finset W := fun i => (Finset.univ.filter (fun x : W =>
    (Finset.univ.filter (fun l => x l = 1)).card = k i)).filter (fun x => x-u i ∈ E)
  let B : J → Finset W := fun j => (Finset.univ.filter (fun y : W =>
    (Finset.univ.filter (fun l => y l = 1)).card = q j)).filter (fun y => y-v j ∈ E)
  let δ := (2 : ℝ)^Module.finrank (ZMod 2) K*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
    Real.sqrt (Fintype.card C)*Real.exp (-Real.log (8/5 : ℝ)*(D-1 : ℕ)))
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hdec : Real.exp (-Real.log (8/5 : ℝ)*(D-1 : ℕ)) ≤ Real.exp (-Real.log (8/5 : ℝ)*R) := by
    have hc : 0 ≤ Real.log (8/5 : ℝ) := Real.log_nonneg (by norm_num)
    have hDR : (R : ℝ) ≤ (D-1 : ℕ) := by exact_mod_cast (show R ≤ D-1 by omega)
    have hh := mul_le_mul_of_nonneg_left hDR hc
    exact Real.exp_le_exp.mpr (by nlinarith only [hh])
  have hmeanbudget : δ ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hdec (by positivity :
      0 ≤ (2 : ℝ)^Module.finrank (ZMod 2) K*((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card C)))
    dsimp only [δ]
    nlinarith only [hh,hcode]
  have hA (i : I) : (A i).Nonempty ∧ ∃ f : A i → E,
      (∀ x, (f x).val = x.val-u i) ∧ ∀ T : Module.Dual (ZMod 2) E, T ≠ 0 →
        |(∑ x : A i, binarySign (T (f x)))/(Fintype.card (A i) : ℝ)| ≤ 13/16 :=
    central_uniform_sliced_sphere_intrinsic_gap K hones e he D R (k i) hn (hk i).1 (hk i).2
      hdistance hRD hRn hcode (u i) (hu i)
  have hB (j : J) : (B j).Nonempty ∧ ∃ g : B j → E,
      (∀ y, (g y).val = y.val-v j) ∧ ∀ T : Module.Dual (ZMod 2) E, T ≠ 0 →
        |(∑ y : B j, binarySign (T (g y)))/(Fintype.card (B j) : ℝ)| ≤ 13/16 :=
    central_uniform_sliced_sphere_intrinsic_gap K hones e he D R (q j) hn (hq j).1 (hq j).2
      hdistance hRD hRn hcode (v j) (hv j)
  choose f hf hfgap using fun i => (hA i).2
  choose g hg hggap using fun j => (hB j).2
  have hAext (i : I) := exists_uniform_bank_label_extension (A i) (hA i).1 (f i)
  have hBext (j : J) := exists_uniform_bank_label_extension (B j) (hB j).1 (g j)
  choose F hF hμ hμmass hμsupport hFchar using hAext
  choose G hG hν hνmass hνsupport hGchar using hBext
  let μ : I → W → ℝ := fun i x => if x ∈ A i then 1/((A i).card : ℝ) else 0
  let ν : J → W → ℝ := fun j y => if y ∈ B j then 1/((B j).card : ℝ) else 0
  have hgap₁ (i : I) (T : Module.Dual (ZMod 2) E) (hT : T ≠ 0) :
      |∑ x, μ i x*binarySign (T (F i x))| ≤ 13/16 := by rw [hFchar i T]; exact hfgap i T hT
  have hgap₂ (j : J) (T : Module.Dual (ZMod 2) E) (hT : T ≠ 0) :
      |∑ y, ν j y*binarySign (T (G j y))| ≤ 13/16 := by rw [hGchar j T]; exact hggap j T hT
  have hmean₁ (l : C) (i : I) :
      |(∑ x : W, μ i x*(if x l = 1 then (1 : ℝ) else 0))-(k i : ℝ)/Fintype.card C| ≤ δ := by
    rw [uniform_bank_weighted_average]
    exact (central_sliced_sphere_coordinate_mean K hones e he D (k i) hn (hk i).1 (hk i).2
      hdistance hmeanbudget (u i) (hu i) l).2
  have hmean₂ (l : C) (j : J) :
      |(∑ y : W, ν j y*(if y l = 1 then (1 : ℝ) else 0))-(q j : ℝ)/Fintype.card C| ≤ δ := by
    rw [uniform_bank_weighted_average]
    exact (central_sliced_sphere_coordinate_mean K hones e he D (q j) hn (hq j).1 (hq j).2
      hdistance hmeanbudget (v j) (hv j) l).2
  letI : Fintype E := Fintype.ofFinite E
  letI : Fintype (Module.Dual (ZMod 2) E) := Fintype.ofInjective
    (fun L : Module.Dual (ZMod 2) E => (L : E → ZMod 2)) DFunLike.coe_injective
  have hdim : Module.finrank (ZMod 2) E ≤ Fintype.card C := by
    have hh := Submodule.finrank_le E
    have hw : Module.finrank (ZMod 2) W = Fintype.card C := by simp [W,Module.finrank_pi_fintype]
    exact hh.trans_eq hw
  have hcard : Fintype.card (Module.Dual (ZMod 2) E) ≤ 2^Fintype.card C := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card,Subspace.dual_finrank_eq]
    exact Nat.pow_le_pow_right (by norm_num) hdim
  have hcardR : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ) ≤ (2 : ℝ)^Fintype.card C := by
    exact_mod_cast (Nat.sub_le (Fintype.card (Module.Dual (ZMod 2) E)) 1).trans hcard
  have hmix₁' : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*(13/16 : ℝ)^Fintype.card I ≤ ε :=
    (mul_le_mul_of_nonneg_right hcardR (by positivity)).trans hmix₁
  have hmix₂' : ((Fintype.card (Module.Dual (ZMod 2) E)-1 : ℕ) : ℝ)*(13/16 : ℝ)^Fintype.card J ≤ ε :=
    (mul_le_mul_of_nonneg_right hcardR (by positivity)).trans hmix₂
  obtain ⟨x,y,hsum,hxpos,hypos,hcols⟩ := exists_sum_constrained_good_columns μ ν hμ hν hμmass hνmass F G
    (13/16) (by norm_num) hgap₁ hgap₂
    (fun l _ x => if x l = 1 then 1 else 0) (fun l _ y => if y l = 1 then 1 else 0)
    (by intro l i x; split_ifs <;> norm_num) (by intro l j y; split_ifs <;> norm_num)
    (fun _ i => (k i : ℝ)/Fintype.card C) (fun _ j => (q j : ℝ)/Fintype.card C)
    δ ε₁ ε₂ ε hδ hε₁ hε₂ hε hεhalf hmean₁ hmean₂ hmix₁' hmix₂' hsmall (0 : E)
  have hxmem (i : I) : x i ∈ A i := by
    by_contra h
    have hz : μ i (x i) = 0 := if_neg h
    have hp := Finset.prod_eq_zero (f := fun i => μ i (x i)) (Finset.mem_univ i) hz
    exact hxpos.ne' hp
  have hymem (j : J) : y j ∈ B j := by
    by_contra h
    have hz : ν j (y j) = 0 := if_neg h
    have hp := Finset.prod_eq_zero (f := fun j => ν j (y j)) (Finset.mem_univ j) hz
    exact hypos.ne' hp
  have hxval (i : I) : (F i (x i)).val = x i-u i := by
    rw [hF i (x i) (hxmem i)]
    exact hf i _
  have hyval (j : J) : (G j (y j)).val = y j-v j := by
    rw [hG j (y j) (hymem j)]
    exact hg j _
  refine ⟨x,y,?_,?_,?_,?_,?_,hcols⟩
  · intro i
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hxmem i)).1).2
  · intro j
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (hymem j)).1).2
  · intro i w hw
    have hh := (Submodule.mem_dualCoannihilator (x i-u i)).mp (Finset.mem_filter.mp (hxmem i)).2
      (e w) (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    rw [map_sub,sub_eq_zero] at hh
    simpa only [he] using hh
  · intro j w hw
    have hh := (Submodule.mem_dualCoannihilator (y j-v j)).mp (Finset.mem_filter.mp (hymem j)).2
      (e w) (Submodule.mem_map.mpr ⟨w,hw,rfl⟩)
    rw [map_sub,sub_eq_zero] at hh
    simpa only [he] using hh
  · have hh := congrArg (fun a : E => a.val) hsum
    simp only [Submodule.coe_add,Submodule.coe_sum,Submodule.coe_zero,hxval,hyval] at hh
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,sub_add_sub_comm] at hh
    exact sub_eq_zero.mp hh
end BinaryAdjacencyRank
