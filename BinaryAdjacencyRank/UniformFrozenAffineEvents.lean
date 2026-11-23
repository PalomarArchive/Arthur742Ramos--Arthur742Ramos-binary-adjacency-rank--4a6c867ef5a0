module
public import BinaryAdjacencyRank.UniformFrozenWeightSlicing
public section
open scoped Classical BigOperators Topology
open Filter
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- Uniform source slicing gives nonempty events in one fixed affine
matrix fibre, for all compatible later reference tables and requested
weights. The frozen set precedes the fibre, table and weight choices. -/
theorem exists_uniform_frozen_affine_events :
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
        ∀ (ref : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2)
          (w : Fin (ell/2) → ℕ) (z : Fin (ell-ell/2) → ℕ)
          (u : Fin (ell/2) → Fin m → ZMod 2) (v : Fin (ell-ell/2) → Fin m → ZMod 2),
          (∀ i, (m : ℝ)/3 ≤ w i ∧ (w i : ℝ) ≤ 2*m/3) →
          (∀ j, (m : ℝ)/3 ≤ z j ∧ (z j : ℝ) ≤ 2*m/3) →
          (∀ i, (∑ l, u i l) = (w i : ZMod 2)) →
          (∀ j, (∑ l, v j l) = (z j : ZMod 2)) →
          (∑ i, u i)+(∑ j, v j) = (∑ i, ref i) →
          (∀ i a, a ∈ K → (∑ l, a l*u i l) = ∑ l, a l*ref (Sum.inl i) l) →
          (∀ j a, a ∈ K → (∑ l, a l*v j l) = ∑ l, a l*ref (Sum.inr j) l) →
          (Finset.univ.filter (fun M : {M : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
            (∑ i, M i) = ∑ i, ref i ∧
            ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} =>
            (∀ i l, l ∈ S → M.val (Sum.inl i) l = u i l) ∧
            (∀ j l, l ∈ S → M.val (Sum.inr j) l = v j l) ∧
            (∀ i, (Finset.univ.filter (fun l => M.val (Sum.inl i) l = 1)).card = w i) ∧
            (∀ j, (Finset.univ.filter (fun l => M.val (Sum.inr j) l = 1)).card = z j) ∧
            ∀ l : {l : Fin m // l ∉ S},
              |((∑ i, if M.val (Sum.inl i) l.val = 1 then (1:ℝ) else 0)+
                  (∑ j, if M.val (Sum.inr j) l.val = 1 then (1:ℝ) else 0))-
                ((∑ i, ((w i-(S.filter (fun a => u i a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S})+
                  (∑ j, ((z j-(S.filter (fun a => v j a = 1)).card : ℕ):ℝ)/Fintype.card {l : Fin m // l ∉ S}))| <
                9*Real.sqrt ((ell : ℝ)*Real.log r))).Nonempty := by
  classical
  obtain ⟨A,hA,hevent⟩ := exists_uniform_frozen_weight_slicing
  refine ⟨A,hA,?_⟩
  filter_upwards [hevent] with r hr
  intro m ell hmlo hmhi hell hellr K hs hones
  obtain ⟨S,hS,hSsmall,hrealize⟩ := hr m ell hmlo hmhi hell hellr K hs hones
  refine ⟨S,hS,hSsmall,?_⟩
  intro ref w z u v hw hz hu hv hsum hureg hvreg
  obtain ⟨x,y,hxf,hyf,hxw,hyw,hxt,hyt,hxy,hcols⟩ := hrealize w z u v hw hz hu hv
  let M : {M : (Fin (ell/2) ⊕ Fin (ell-ell/2)) → Fin m → ZMod 2 //
      (∑ i, M i) = ∑ i, ref i ∧
      ∀ i a, a ∈ K → (∑ l, a l*M i l) = ∑ l, a l*ref i l} :=
    ⟨Sum.elim x y,by
      constructor
      · simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using hxy.trans hsum
      · intro i a ha
        cases i with
        | inl i => exact (hxt i a ha).trans (hureg i a ha)
        | inr j => exact (hyt j a ha).trans (hvreg j a ha)⟩
  exact ⟨M,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxf,hyf,hxw,hyw,hcols⟩⟩
end BinaryAdjacencyRank
