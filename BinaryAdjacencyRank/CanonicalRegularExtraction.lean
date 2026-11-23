module
public import BinaryAdjacencyRank.CanonicalPhysicalReserveDegrees
public import BinaryAdjacencyRank.PhysicalReserveRegularExtraction
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

/-- The installed canonical reserve converts corrected ordinary degrees
and bounded controller errors into an actual induced regular subgraph.
Physical distinctness, adjacency and the even defect constraint are internal. -/
theorem canonical_regular_order_of_correction {N : ℕ} (G : SimpleGraph (Fin N))
    {r c₀ C₁ κ F : ℝ} {t h M : ℕ} (pattern : SourceReservePattern r t h M)
    (data : CanonicalReserveData G pattern c₀ C₁ κ F)
    (x : canonicalReferenceConfigurations data)
    (hord : ∀ o : Fin h,
      (G.comap (Sum.elim (fun p => (x p).val)
        (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inr o))=pattern.target)
    (hctrl : ∀ c : Fin t,
      |(pattern.target:ℝ)-(G.comap (Sum.elim (fun p => (x p).val)
        (fun a : pattern.R => data.reserve (pattern.baseline a)))).degree (.inl (.inl c))| ≤ (M:ℝ)) :
    t+h+Fintype.card pattern.R ≤ reg G := by
  classical
  let Main := Fin t ⊕ Fin h
  let controllers : Finset Main := Finset.univ.image Sum.inl
  let e : Fin t ≃ controllers := {
    toFun := fun c => ⟨.inl c,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩⟩
    invFun := fun p => (Finset.mem_image.mp p.property).choose
    left_inv := by
      intro c
      have hh := (Finset.mem_image.mp (show (.inl c:Main) ∈ controllers from
        Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩)).choose_spec.2
      exact Sum.inl.inj hh
    right_inv := by
      intro p
      apply Subtype.ext
      exact (Finset.mem_image.mp p.property).choose_spec.2 }
  have hx : Function.Injective (fun p : Main => (x p).val) := by
    intro p q hpq
    change (x p).val=(x q).val at hpq
    by_contra hne
    have hd := data.bank_disjoint (show (.inl p:Main ⊕ pattern.Q) ≠ .inl q from
      fun hh => hne (Sum.inl.inj hh))
    have hp := (Finset.mem_filter.mp (x p).property).1
    have hq := (Finset.mem_filter.mp (x q).property).1
    exact Finset.disjoint_left.mp hd hp (hpq ▸ hq)
  have hdis (p : Main) (q : pattern.Q) : (x p).val ≠ data.reserve q := by
    intro he
    have hd := data.bank_disjoint (show (.inl p:Main ⊕ pattern.Q) ≠ .inr q from Sum.inl_ne_inr)
    have hp := (Finset.mem_filter.mp (x p).property).1
    exact Finset.disjoint_left.mp hd hp (he ▸ data.reserve_bank q)
  have hmain (p : Main) (q : pattern.Q) :
      G.Adj (x p).val (data.reserve q) ↔ pattern.H.Adj (.inl p) (.inr q) := by
    have hh := data.main_reserve_matrix p (x p).val (x p).property q
    have he : G.Adj (data.reserve q) (x p).val ↔ pattern.H.Adj (.inr q) (.inl p) := by
      by_cases hg : G.Adj (data.reserve q) (x p).val <;>
        by_cases hH : pattern.H.Adj (.inr q) (.inl p) <;>
        simp [SimpleGraph.adjMatrix_apply,hg,hH] at hh ⊢
    exact (G.adj_comm _ _).trans (he.trans (pattern.H.adj_comm _ _))
  have hreserve (q q' : pattern.Q) :
      G.Adj (data.reserve q) (data.reserve q') ↔ pattern.H.Adj (.inr q) (.inr q') := by
    have hh := data.reserve_matrix q q'
    by_cases hg : G.Adj (data.reserve q) (data.reserve q') <;>
      by_cases hH : pattern.H.Adj (.inr q) (.inr q') <;>
      simp [SimpleGraph.adjMatrix_apply,hg,hH] at hh ⊢
  have hh := regular_order_of_physical_reserve_correction G pattern.H
    (fun p => (x p).val) data.reserve hx data.reserve_injective hdis pattern.main_empty hmain hreserve
    pattern.baseline pattern.baseline_injective controllers pattern.target pattern.target_even (M:ℝ)
    pattern.baseline_reserve_degree (by
      intro p hp
      cases p with
      | inl c => exact False.elim (hp (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩))
      | inr o => exact hord o) (by
      intro p hp
      obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hp
      simpa only [Int.cast_sub,Int.cast_natCast] using hctrl c) (by
      intro u heven hbound
      let u₀ : Fin t → ℤ := fun c => u (e c)
      have heven₀ : Even (∑ c, u₀ c) := by
        have heq := e.sum_comp u
        dsimp only [u₀]
        rw [heq]
        exact heven
      have hbound₀ (c : Fin t) : |u₀ c| ≤ (M:ℤ) := by
        have hh := hbound (e c)
        dsimp only [u₀]
        exact_mod_cast hh
      obtain ⟨s,hs,hR,hO,hC⟩ := pattern.correction u₀ hbound₀ heven₀
      refine ⟨s,hs,hR,?_,?_⟩
      · intro p hp
        cases p with
        | inl c => exact False.elim (hp (Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩))
        | inr o => exact hO o
      · intro p
        have heq : (e (e.symm p)).val=p.val := congrArg Subtype.val (e.apply_symm_apply p)
        have hc := hC (e.symm p)
        change ((pattern.H.comap (Sum.map id s)).degree (.inl (e (e.symm p)).val):ℤ)=
          ((pattern.H.comap (Sum.map id pattern.baseline)).degree (.inl (e (e.symm p)).val):ℤ)+
            u (e (e.symm p)) at hc
        rw [e.apply_symm_apply] at hc
        exact hc)
  simpa only [Fintype.card_sum,Fintype.card_fin] using hh
end BinaryAdjacencyRank
