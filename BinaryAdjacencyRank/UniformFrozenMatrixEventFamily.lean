module
public import BinaryAdjacencyRank.UniformFrozenAffineEvents
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- One weight/table event family in the fixed affine incidence fibre
works for every later reference matrix and central parity-compatible weight
request. Its data type has exactly the entropy used by replacement. -/
theorem exists_uniform_frozen_matrix_event_family :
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
        ∀ ref : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2,
        ∃ P : (((Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin (m+1)) ×
          ((Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin S.card → ZMod 2)) →
          Finset {N : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, N i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j},
          ∀ B : {N : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, N i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j},
          ∀ w : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin (m+1),
            (∀ i, (m:ℝ)/3 ≤ (w i:ℕ) ∧ ((w i:ℕ):ℝ) ≤ 2*m/3) →
            (∀ i, (∑ l, B.val i l) = ((w i:ℕ):ZMod 2)) →
            ∃ β : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin S.card → ZMod 2,
              (P (w,β)).Nonempty ∧ ∀ N ∈ P (w,β),
                (∀ i l, l ∈ S → N.val i l = B.val i l) ∧
                (∀ i, (Finset.univ.filter (fun l => N.val i l=1)).card = (w i:ℕ)) ∧
                ∀ l : {l : Fin m // l ∉ S},
                  |(∑ i, if N.val i l.val=1 then (1:ℝ) else 0)-
                    (∑ i, (((w i:ℕ)-(S.filter (fun a => B.val i a=1)).card:ℕ):ℝ)/
                      Fintype.card {l : Fin m // l ∉ S})| < 9*Real.sqrt ((ell:ℝ)*Real.log r) := by
  classical
  obtain ⟨A,hA,hevent⟩ := exists_uniform_frozen_affine_events
  refine ⟨A,hA,?_⟩
  filter_upwards [hevent] with r hr
  intro m ell hmlo hmhi hell hellr K hs hones
  obtain ⟨S,hS,hSsmall,hslice⟩ := hr m ell hmlo hmhi hell hellr K hs hones
  refine ⟨S,hS,hSsmall,?_⟩
  intro ref
  let I := Fin (ell/2) ⊕ Fin (ell-ell/2)
  let Fibre := {N : I → Fin m → ZMod 2 // (∑ i, N i) = ∑ i, ref i ∧
    ∀ i a, a ∈ K → (∑ j, a j*N i j) = ∑ j, a j*ref i j}
  let eS : S ≃ Fin S.card := by simpa only [Fintype.card_coe] using Fintype.equivFin S
  let table := fun (β : I → Fin S.card → ZMod 2) (i : I) (l : Fin m) =>
    if hl : l ∈ S then β i (eS ⟨l,hl⟩) else 0
  let P : ((I → Fin (m+1)) × (I → Fin S.card → ZMod 2)) → Finset Fibre := fun b =>
    Finset.univ.filter (fun N =>
      (∀ i l, l ∈ S → N.val i l=table b.2 i l) ∧
      (∀ i, (Finset.univ.filter (fun l => N.val i l=1)).card = (b.1 i:ℕ)) ∧
      ∀ l : {l : Fin m // l ∉ S},
        |(∑ i, if N.val i l.val=1 then (1:ℝ) else 0)-
          (∑ i, (((b.1 i:ℕ)-(S.filter (fun a => table b.2 i a=1)).card:ℕ):ℝ)/
            Fintype.card {l : Fin m // l ∉ S})| < 9*Real.sqrt ((ell:ℝ)*Real.log r))
  refine ⟨P,?_⟩
  intro B w hw hp
  let β : I → Fin S.card → ZMod 2 := fun i l => B.val i (eS.symm l).val
  have htable (i : I) (l : Fin m) (hl : l ∈ S) : table β i l = B.val i l := by
    dsimp only [table]
    rw [dif_pos hl]
    exact congrArg (fun x : S => B.val i x.val) (eS.symm_apply_apply ⟨l,hl⟩)
  have hcount (i : I) : (S.filter (fun a => table β i a=1)).card =
      (S.filter (fun a => B.val i a=1)).card := by
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro l hl
    rw [htable i l hl]
  obtain ⟨N,hN⟩ := hslice ref (fun i => (w (Sum.inl i):ℕ)) (fun j => (w (Sum.inr j):ℕ))
    (fun i => B.val (Sum.inl i)) (fun j => B.val (Sum.inr j))
    (fun i => hw (Sum.inl i)) (fun j => hw (Sum.inr j))
    (fun i => hp (Sum.inl i)) (fun j => hp (Sum.inr j))
    (by simpa only [Fintype.sum_sum_type] using B.property.1)
    (fun i a ha => B.property.2 (Sum.inl i) a ha) (fun j a ha => B.property.2 (Sum.inr j) a ha)
  obtain ⟨hxf,hyf,hxw,hyw,hcol⟩ := (Finset.mem_filter.mp hN).2
  have hNP : N ∈ P (w,β) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_,?_⟩
    · intro i l hl
      rw [htable i l hl]
      cases i with
      | inl i => exact hxf i l hl
      | inr j => exact hyf j l hl
    · intro i
      cases i with
      | inl i => exact hxw i
      | inr j => exact hyw j
    · intro l
      simp_rw [hcount]
      simpa only [I,Fintype.sum_sum_type] using hcol l
  refine ⟨β,⟨N,hNP⟩,?_⟩
  intro N hN
  obtain ⟨hf,hw',hc⟩ := (Finset.mem_filter.mp hN).2
  refine ⟨fun i l hl => (hf i l hl).trans (htable i l hl),hw',?_⟩
  intro l
  simpa only [hcount] using hc l
end BinaryAdjacencyRank
