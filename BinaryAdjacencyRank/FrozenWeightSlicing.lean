module
public import BinaryAdjacencyRank.FreeWeightSlicing
public import BinaryAdjacencyRank.FrozenCoordinates
public import BinaryAdjacencyRank.CoefficientDuality
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Full finite weight slicing with a frozen reference table. Requested
original row weights and all original code tests are preserved, column
parities equal the reference, and every unfrozen column is concentrated. -/
theorem exists_frozen_coordinate_weight_slicing {I J C : Type*}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype J] [DecidableEq J] [Nonempty J]
    [Fintype C] [DecidableEq C]
    (K : Submodule (ZMod 2) (C → ZMod 2)) (hones : (fun _ : C => (1 : ZMod 2)) ∈ K)
    (S : Finset C)
    (π : (C → ZMod 2) →ₗ[ZMod 2] ({l : C // l ∉ S} → ZMod 2))
    (hπ : ∀ w l, π w l = w l.val) (D R : ℕ)
    (hn : 2 ≤ Fintype.card C) (hdeleted : (S.card : ℝ) ≤ (Fintype.card C : ℝ)/12)
    (hdistance : ∀ w ∈ K.map π, w ≠ 0 → w ≠ (fun _ => 1) →
      D+1 ≤ min (Finset.univ.filter (fun l => w l = 1)).card
        (Fintype.card {l : C // l ∉ S}-(Finset.univ.filter (fun l => w l = 1)).card))
    (hRD : 2*R < D+1) (hRn : 2*R < Fintype.card {l : C // l ∉ S})
    (hcode : (2 : ℝ)^Module.finrank (ZMod 2) (K.map π) *
      ((Real.exp 1^2/Real.sqrt (2*Real.pi))*Real.sqrt (Fintype.card {l : C // l ∉ S})*
        Real.exp (-Real.log (8/5 : ℝ)*R)) ≤ 1/8)
    (w : I → ℕ) (z : J → ℕ)
    (hw : ∀ i, (Fintype.card C : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*Fintype.card C/3)
    (hz : ∀ j, (Fintype.card C : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*Fintype.card C/3)
    (u : I → C → ZMod 2) (v : J → C → ZMod 2)
    (hu : ∀ i, (∑ l, u i l) = (w i : ZMod 2)) (hv : ∀ j, (∑ l, v j l) = (z j : ZMod 2))
    (ε ε₁ ε₂ : ℝ) (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (hmix₁ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card I ≤ ε)
    (hmix₂ : (2 : ℝ)^Fintype.card {l : C // l ∉ S}*(13/16 : ℝ)^Fintype.card J ≤ ε)
    (hsmall : (1+4*ε)*((Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₁^2/(4*Fintype.card I)))+
      (Fintype.card {l : C // l ∉ S} : ℝ)*(2*Real.exp (-ε₂^2/(4*Fintype.card J)))) < 1) :
    ∃ x : I → C → ZMod 2, ∃ y : J → C → ZMod 2,
      (∀ i l, l ∈ S → x i l = u i l) ∧ (∀ j l, l ∈ S → y j l = v j l) ∧
      (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = w i) ∧
      (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = z j) ∧
      (∀ i a, a ∈ K → (∑ l, a l*x i l) = ∑ l, a l*u i l) ∧
      (∀ j a, a ∈ K → (∑ l, a l*y j l) = ∑ l, a l*v j l) ∧
      (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
      ∀ l : {l : C // l ∉ S},
        |((∑ i, if x i l.val = 1 then (1 : ℝ) else 0)+(∑ j, if y j l.val = 1 then (1 : ℝ) else 0))-
          ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S})+
            (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ) : ℝ)/Fintype.card {l : C // l ∉ S}))| <
        ε₁+ε₂+((Fintype.card I : ℝ)+Fintype.card J)*
          ((2 : ℝ)^Module.finrank (ZMod 2) (K.map π)*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
            Real.sqrt (Fintype.card {l : C // l ∉ S})*Real.exp (-Real.log (8/5 : ℝ)*D))) := by
  classical
  let C' := {l : C // l ∉ S}
  let K' := K.map π
  let k : I → ℕ := fun i => w i-(S.filter (fun l => u i l = 1)).card
  let q : J → ℕ := fun j => z j-(S.filter (fun l => v j l = 1)).card
  let u' : I → C' → ZMod 2 := fun i l => u i l.val
  let v' : J → C' → ZMod 2 := fun j l => v j l.val
  have hones' : (fun _ : C' => (1 : ZMod 2)) ∈ K' := by
    refine Submodule.mem_map.mpr ⟨(fun _ => 1),hones,?_⟩
    funext l
    rw [hπ]
  have hS : 12*S.card ≤ Fintype.card C := by
    exact_mod_cast (show (12 : ℝ)*S.card ≤ Fintype.card C by linarith only [hdeleted])
  have hn' : 2 ≤ Fintype.card C' := by
    rw [surviving_coordinate_card]
    omega
  have hkw (i : I) := frozen_adjusted_weight_central (Fintype.card C) S.card (w i)
    (S.filter (fun l => u i l = 1)).card hdeleted
    (Finset.card_le_card (Finset.filter_subset _ _)) (hw i).1 (hw i).2
  have hqz (j : J) := frozen_adjusted_weight_central (Fintype.card C) S.card (z j)
    (S.filter (fun l => v j l = 1)).card hdeleted
    (Finset.card_le_card (Finset.filter_subset _ _)) (hz j).1 (hz j).2
  have hk (i : I) : (Fintype.card C' : ℝ)/4 ≤ k i ∧ (k i : ℝ) ≤ 3*Fintype.card C'/4 := by
    rw [surviving_coordinate_card]
    exact (hkw i).2
  have hq (j : J) : (Fintype.card C' : ℝ)/4 ≤ q j ∧ (q j : ℝ) ≤ 3*Fintype.card C'/4 := by
    rw [surviving_coordinate_card]
    exact (hqz j).2
  have hu' (i : I) : (∑ l : C', u' i l) = (k i : ZMod 2) :=
    frozen_adjusted_reference_parity S (u i) (w i) (hu i) (hkw i).1
  have hv' (j : J) : (∑ l : C', v' j l) = (q j : ZMod 2) :=
    frozen_adjusted_reference_parity S (v j) (z j) (hv j) (hqz j).1
  obtain ⟨e',he'⟩ := exists_coefficient_dot_duality (J := C')
  obtain ⟨xf,yf,hxfWeight,hyfWeight,hxfTrace,hyfTrace,hsumFree,hcols⟩ :=
    exists_free_coordinate_weight_slicing K' hones' e' he' (D+1) R hn' hdistance hRD hRn hcode
      k q hk hq u' v' hu' hv' ε ε₁ ε₂ hε hεhalf hε₁ hε₂ hmix₁ hmix₂ hsmall
  choose x hxFrozen hxFree hxWeight hxTrace using fun i => exists_frozen_word_extension S (u i) (xf i)
  choose y hyFrozen hyFree hyWeight hyTrace using fun j => exists_frozen_word_extension S (v j) (yf j)
  refine ⟨x,y,hxFrozen,hyFrozen,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hxWeight i,hxfWeight i]
    have hi := (hkw i).1
    dsimp only [k]
    omega
  · intro j
    rw [hyWeight j,hyfWeight j]
    have hj := (hqz j).1
    dsimp only [q]
    omega
  · intro i a ha
    apply hxTrace i a
    have hh := hxfTrace i (π a) (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
    simpa only [hπ] using hh
  · intro j a ha
    apply hyTrace j a
    have hh := hyfTrace j (π a) (Submodule.mem_map.mpr ⟨a,ha,rfl⟩)
    simpa only [hπ] using hh
  · funext l
    simp only [Pi.add_apply,Finset.sum_apply]
    by_cases hl : l ∈ S
    · have hx (i : I) : x i l = u i l := hxFrozen i l hl
      have hy (j : J) : y j l = v j l := hyFrozen j l hl
      simp_rw [hx,hy]
    · have hh := congrFun hsumFree (⟨l,hl⟩ : C')
      simp only [Pi.add_apply,Finset.sum_apply] at hh
      have hx (i : I) : x i l = xf i ⟨l,hl⟩ := hxFree i ⟨l,hl⟩
      have hy (j : J) : y j l = yf j ⟨l,hl⟩ := hyFree j ⟨l,hl⟩
      simp_rw [hx,hy]
      exact hh
  · intro l
    simp_rw [hxFree,hyFree]
    simpa only [Nat.add_sub_cancel,k,q] using hcols l
end BinaryAdjacencyRank
