module
public import BinaryAdjacencyRank.BlockChoiceAnchors
public import BinaryAdjacencyRank.ReserveRowParityCompletion
public import BinaryAdjacencyRank.SelectedDegreeParity
public section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A whole-alternative reserve selection family can be parity-completed
once, preserving every selected graph. Only its baseline reserve degrees
must be even; the main graph may be specified later. -/
theorem exists_selection_family_reserve_completion {P Q C S B : Type*}
    [Fintype P] [Fintype Q] [Fintype C] [DecidableEq P] [DecidableEq Q] [DecidableEq C]
    (G : SimpleGraph (P ⊕ Q)) (f : S → C → Q) (hf : ∀ s, Function.Injective (f s))
    (baseline : S) (block : Q → B) (alt : Q → Bool) (baseBits : B → Bool)
    (hbaseline : ∀ q, q ∈ Finset.univ.image (f baseline) ↔ alt q = baseBits (block q))
    (hblock : ∀ b, ∃ q ∈ Finset.univ.image (f baseline), block q = b)
    (hchoices : ∀ s, ∃ bits : B → Bool, ∀ c, alt (f s c) = bits (block (f s c)))
    (heven : ∀ c, Even ((G.comap (Sum.map id (f baseline))).degree (Sum.inr c))) :
    let R := Finset.univ.image (f baseline)
    let A := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
    ∃ H : SimpleGraph (P ⊕ Q),
      (∀ q, (∑ v ∈ A, H.adjMatrix (ZMod 2) (Sum.inr q) v) = 0) ∧
      (∀ p p', H.Adj (Sum.inl p) (Sum.inl p') ↔ G.Adj (Sum.inl p) (Sum.inl p')) ∧
      (∀ s, H.comap (Sum.map id (f s)) = G.comap (Sum.map id (f s))) ∧
      ∀ s v, (H.comap (Sum.map id (f s))).degree v = (G.comap (Sum.map id (f s))).degree v := by
  classical
  dsimp only
  let R := Finset.univ.image (f baseline)
  let A := (Finset.univ.image (Sum.inl : P → P ⊕ Q)) ∪ R.image Sum.inr
  let F : S → P ⊕ C → P ⊕ Q := fun s => Sum.map id (f s)
  have hF (s : S) : Function.Injective (F s) := Sum.map_injective.mpr ⟨Function.injective_id,hf s⟩
  have hmem (s : S) (q : Q) : Sum.inr q ∈ Finset.univ.image (F s) ↔ q ∈ Finset.univ.image (f s) := by
    constructor
    · intro hq
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hq
      rcases c with p|c
      · cases hc
      · exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,Sum.inr.inj hc⟩
    · intro hq
      obtain ⟨c,_,hc⟩ := Finset.mem_image.mp hq
      exact Finset.mem_image.mpr ⟨Sum.inr c,Finset.mem_univ _,congrArg Sum.inr hc⟩
  have hA : Finset.univ.image (F baseline) = A := by
    ext v
    constructor
    · intro hv
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hv
      rcases c with p|c
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f baseline c,
          Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,rfl⟩)
    · intro hv
      rcases Finset.mem_union.mp hv with hv|hv
      · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨Sum.inl p,Finset.mem_univ _,rfl⟩
      · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hv
        exact (hmem baseline q).mpr hq
  obtain ⟨anchor,hanchor,hblocks,hno⟩ := exists_block_choice_anchors R block alt baseBits hbaseline hblock
  let Allowed : Finset (P ⊕ Q) → Prop := fun T => ∃ s, T = Finset.univ.image (F s)
  have hallowed : ∀ T, Allowed T → ∀ q, q ∉ R → ¬(Sum.inr q ∈ T ∧ Sum.inr (anchor q) ∈ T) := by
    intro T hT q hq hboth
    obtain ⟨s,rfl⟩ := hT
    have hbits : ∃ bits : B → Bool, ∀ q ∈ Finset.univ.image (f s), alt q = bits (block q) := by
      obtain ⟨bits,hbits⟩ := hchoices s
      refine ⟨bits,?_⟩
      intro q hq
      obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
      exact hbits c
    exact hno _ hbits q hq ⟨(hmem s q).mp hboth.1,(hmem s (anchor q)).mp hboth.2⟩
  have hselected : ∀ q ∈ R, (∑ v ∈ A, G.adjMatrix (ZMod 2) (Sum.inr q) v) = 0 := by
    intro q hq
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    have hh := even_selected_degree_adjacency_row_zero G (F baseline) (hF baseline) (Sum.inr c) (heven c)
    rw [hA] at hh
    exact hh
  obtain ⟨H,hrows,hbase,hchoice⟩ := exists_reserve_rows_compatible_completion G R anchor
    (fun q _ => hanchor q) Allowed hallowed hselected
  have hadj (s : S) (v w : P ⊕ C) : H.Adj (F s v) (F s w) ↔ G.Adj (F s v) (F s w) :=
    hchoice _ ⟨s,rfl⟩ _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩)
      _ (Finset.mem_image.mpr ⟨w,Finset.mem_univ _,rfl⟩)
  refine ⟨H,hrows,?_,?_,?_⟩
  · intro p p'
    exact hbase _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩))
      _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p',Finset.mem_univ _,rfl⟩))
  · intro s
    ext v w
    exact hadj s v w
  · intro s v
    have h₁ := (H.comap (F s)).degree_eq_sum_if_adj (R := ℕ) v
    have h₂ := (G.comap (F s)).degree_eq_sum_if_adj (R := ℕ) v
    simp only [Nat.cast_id] at h₁ h₂
    rw [h₁,h₂]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : G.Adj (F s v) (F s w)
    · simp only [SimpleGraph.comap_adj,ite_true,ite_false,h,(hadj s v w).mpr h]
    · have hh : ¬H.Adj (F s v) (F s w) := fun hh => h ((hadj s v w).mp hh)
      simp only [SimpleGraph.comap_adj,ite_true,ite_false,h,hh]
end BinaryAdjacencyRank
