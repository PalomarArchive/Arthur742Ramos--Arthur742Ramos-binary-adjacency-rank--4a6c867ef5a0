module
public import BinaryAdjacencyRank.UniformSlicingParameters
public import BinaryAdjacencyRank.SourceSlicingColumnErrorBound
public import BinaryAdjacencyRank.ProjectedSurvivingCode
public import BinaryAdjacencyRank.FrozenWeightSlicing
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Uniform source-scale weight slicing of an actual registered binary
code. The frozen set is chosen before the requested weights and reference
table. Every later central parity-compatible request is realized with the
original code tests and column sums and the source square-root error. -/
theorem exists_uniform_frozen_weight_slicing :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℝ in atTop, ∀ m ell : ℕ,
      Real.exp ((49/100 : ℝ)*Real.log r) ≤ (m : ℝ) →
      (m : ℝ) ≤ Real.exp ((51/100 : ℝ)*Real.log r) →
      Real.exp ((97/100 : ℝ)*Real.log r) ≤ (ell : ℝ) → (ell : ℝ) ≤ r →
      ∀ K : Submodule (ZMod 2) (Fin m → ZMod 2),
      (Module.finrank (ZMod 2) K : ℝ) ≤ Real.exp ((1/100 : ℝ)*Real.log r) →
      (fun _ : Fin m => (1:ZMod 2)) ∈ K →
      ∃ S : Finset (Fin m),
        (S.card : ℝ) ≤ A*((Module.finrank (ZMod 2) K : ℝ)+Real.log r)^2 ∧
        (S.card : ℝ) ≤ (m : ℝ)/24 ∧
        ∀ (w : Fin (ell/2) → ℕ) (z : Fin (ell-ell/2) → ℕ)
          (u : Fin (ell/2) → Fin m → ZMod 2) (v : Fin (ell-ell/2) → Fin m → ZMod 2),
          (∀ i, (m : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*m/3) →
          (∀ j, (m : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*m/3) →
          (∀ i, (∑ l, u i l) = (w i : ZMod 2)) →
          (∀ j, (∑ l, v j l) = (z j : ZMod 2)) →
          ∃ x : Fin (ell/2) → Fin m → ZMod 2,
          ∃ y : Fin (ell-ell/2) → Fin m → ZMod 2,
            (∀ i l, l ∈ S → x i l = u i l) ∧ (∀ j l, l ∈ S → y j l = v j l) ∧
            (∀ i, (Finset.univ.filter (fun l => x i l = 1)).card = w i) ∧
            (∀ j, (Finset.univ.filter (fun l => y j l = 1)).card = z j) ∧
            (∀ i a, a ∈ K → (∑ l, a l*x i l) = ∑ l, a l*u i l) ∧
            (∀ j a, a ∈ K → (∑ l, a l*y j l) = ∑ l, a l*v j l) ∧
            (∑ i, x i)+(∑ j, y j) = (∑ i, u i)+(∑ j, v j) ∧
            ∀ l : {l : Fin m // l ∉ S},
              |((∑ i, if x i l.val = 1 then (1:ℝ) else 0)+
                  (∑ j, if y j l.val = 1 then (1:ℝ) else 0))-
                ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S})+
                  (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S}))| <
                9*Real.sqrt ((ell : ℝ)*Real.log r) := by
  classical
  let C : ℝ := Real.exp 1^2/Real.sqrt (2*Real.pi)
  let κ : ℝ := Real.log (8/5 : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  have hκ : 0 < κ := Real.log_pos (by norm_num)
  obtain ⟨B,hB,hevent⟩ := exists_uniform_source_slicing_parameters C κ hC hκ
  refine ⟨4*(B+2),by positivity,?_⟩
  filter_upwards [hevent,Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ))]
    with r hr hL
  intro m ell hmlo hmhi hell hellr K hs hones
  let s := Module.finrank (ZMod 2) K
  let D := ⌈3*(B+2)*((s : ℝ)+Real.log r)⌉₊
  let R := D/3
  obtain ⟨hm2,hD,hDu,hDm,hsD,hRD,hJ,hsphere,ha,hb,hmix,hbias,htail⟩ := hr m ell s hmlo hmhi hell hellr hs
  have hlarge : s*D < m := by
    have hh : ((s*D : ℕ):ℝ) < m := by
      rw [Nat.cast_mul]
      have hmpos : (0:ℝ)<m := by exact_mod_cast (show 0<m by omega)
      linarith only [hsD,hmpos]
    exact_mod_cast hh
  obtain ⟨S,hS,hSm,π,hπ,hones',hdim,hdistance⟩ := exists_deleted_projected_code K D hones (by simpa only [s,Fintype.card_fin] using hlarge)
  have hScast : (S.card : ℝ) ≤ (s : ℝ)*D := by exact_mod_cast hS
  have hSsmall := hScast.trans hsD
  have hSquad : (S.card : ℝ) ≤ 4*(B+2)*((s : ℝ)+Real.log r)^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hDu (Nat.cast_nonneg s : (0:ℝ) ≤ s)
    have h₂ : (s : ℝ) ≤ (s : ℝ)+Real.log r := by linarith only [hL]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 4*(B+2)*((s : ℝ)+Real.log r) by positivity)
    nlinarith only [hScast,h₁,h₃]
  refine ⟨S,hSquad,hSsmall,?_⟩
  intro w z u v hw hz hu hv
  letI : Nonempty (Fin (ell/2)) := ⟨⟨0,ha⟩⟩
  letI : Nonempty (Fin (ell-ell/2)) := ⟨⟨0,hb⟩⟩
  have hfree : Fintype.card {l : Fin m // l ∉ S} = m-S.card := by
    rw [surviving_coordinate_card,Fintype.card_fin]
  have hfreele : Fintype.card {l : Fin m // l ∉ S} ≤ m := by rw [hfree]; omega
  have hRfree : 2*R < Fintype.card {l : Fin m // l ∉ S} := by
    rw [hfree]
    exact (hJ S.card hScast).2
  have hcode := (hsphere (Fintype.card {l : Fin m // l ∉ S}) (Module.finrank (ZMod 2) (K.map π)) hfreele hdim).1
  have hcoord := (hsphere (Fintype.card {l : Fin m // l ∉ S}) (Module.finrank (ZMod 2) (K.map π)) hfreele hdim).2
  have hmix' := hmix (Fintype.card {l : Fin m // l ∉ S}) hfreele
  have htail' := htail (Fintype.card {l : Fin m // l ∉ S}) hfreele
  have hεhalf : Real.exp (-40*Real.log r) ≤ 1/2 := by
    have hh : -40*Real.log r ≤ -1 := by linarith only [hL]
    apply (Real.exp_le_exp.mpr hh).trans
    rw [Real.exp_neg]
    apply (inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0:ℝ)<1/2)).mpr
    norm_num
    have hh' := Real.add_one_le_exp (1:ℝ)
    linarith only [hh']
  obtain ⟨x,y,hxf,hyf,hxw,hyw,hxt,hyt,hsum,hcols⟩ :=
    exists_frozen_coordinate_weight_slicing K hones S π hπ D R (by simpa using hm2)
      (by simpa using (hSsmall.trans (by linarith only [(Nat.cast_nonneg m : (0:ℝ) ≤ m)] : (m:ℝ)/24 ≤ m/12)))
      hdistance hRD hRfree (by simpa only [C,κ,R,D,mul_assoc] using hcode)
      w z (by simpa only [Fintype.card_fin] using hw) (by simpa only [Fintype.card_fin] using hz)
      u v hu hv (Real.exp (-40*Real.log r)) (4*Real.sqrt ((ell/2 : ℕ)*Real.log r))
      (4*Real.sqrt ((ell-ell/2 : ℕ)*Real.log r)) (Real.exp_pos _).le hεhalf
      (by positivity) (by positivity) (by simpa only [Fintype.card_fin] using hmix'.1)
      (by simpa only [Fintype.card_fin] using hmix'.2) (by simpa only [Fintype.card_fin] using htail')
  refine ⟨x,y,hxf,hyf,hxw,hyw,hxt,hyt,hsum,?_⟩
  intro l
  apply (hcols l).trans_le
  simp only [Fintype.card_fin]
  have hbias' : ((ell/2 : ℕ):ℝ)+((ell-ell/2 : ℕ):ℝ) = ell := by
    exact_mod_cast (show ell/2+(ell-ell/2)=ell by omega)
  have htotal : (((ell/2 : ℕ):ℝ)+((ell-ell/2 : ℕ):ℝ))*
      ((2:ℝ)^Module.finrank (ZMod 2) (K.map π)*(C*Real.sqrt (Fintype.card {l : Fin m // l ∉ S})*Real.exp (-κ*D))) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hcoord (Nat.cast_nonneg ell : (0:ℝ) ≤ ell)
    rw [hbias']
    simpa only [D,mul_assoc] using hh.trans hbias
  have herr := source_slicing_column_error_bound ell (ell/2 : ℕ) (ell-ell/2 : ℕ) (Real.log r)
    (by exact_mod_cast (show 1≤ell by omega)) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hbias' hL
  have htotal' : (((ell/2 : ℕ):ℝ)+((ell-ell/2 : ℕ):ℝ))*
      ((2:ℝ)^Module.finrank (ZMod 2) (K.map π)*((Real.exp 1^2/Real.sqrt (2*Real.pi))*
        Real.sqrt (Fintype.card {l : Fin m // l ∉ S})*Real.exp (-Real.log (8/5:ℝ)*D))) ≤ 1 := htotal
  linarith only [htotal',herr]
end BinaryAdjacencyRank
