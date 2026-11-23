module
public import BinaryAdjacencyRank.RowCharacterQuotient
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Pairing two incidence-row variations is exactly the zero-sum row
variation space over their product, including every sum relation. -/
theorem exists_sum_zero_row_product_equiv {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F] :
    ∃ e : (sumZeroRowSpace (I := I) (E := E) × sumZeroRowSpace (I := I) (E := F)) ≃ₗ[ZMod 2]
        sumZeroRowSpace (I := I) (E := E × F),
      ∀ M N i, (e (M,N)).val i = (M.val i,N.val i) := by
  let toFun := fun MN : sumZeroRowSpace (I := I) (E := E) × sumZeroRowSpace (I := I) (E := F) =>
    (⟨(fun i => (MN.1.val i,MN.2.val i)),by
      apply (mem_sumZeroRowSpace _).mpr
      apply Prod.ext
      · simpa only [Prod.fst_sum,Prod.fst_zero] using (mem_sumZeroRowSpace MN.1.val).mp MN.1.property
      · simpa only [Prod.snd_sum,Prod.snd_zero] using (mem_sumZeroRowSpace MN.2.val).mp MN.2.property⟩ :
      sumZeroRowSpace (I := I) (E := E × F))
  let invFun := fun M : sumZeroRowSpace (I := I) (E := E × F) =>
    ((⟨(fun i => (M.val i).1),by
      apply (mem_sumZeroRowSpace _).mpr
      have hh := congrArg Prod.fst ((mem_sumZeroRowSpace M.val).mp M.property)
      simpa only [Prod.fst_sum,Prod.fst_zero] using hh⟩ : sumZeroRowSpace (I := I) (E := E)),
     (⟨(fun i => (M.val i).2),by
      apply (mem_sumZeroRowSpace _).mpr
      have hh := congrArg Prod.snd ((mem_sumZeroRowSpace M.val).mp M.property)
      simpa only [Prod.snd_sum,Prod.snd_zero] using hh⟩ : sumZeroRowSpace (I := I) (E := F)))
  let e : (sumZeroRowSpace (I := I) (E := E) × sumZeroRowSpace (I := I) (E := F)) ≃ₗ[ZMod 2]
      sumZeroRowSpace (I := I) (E := E × F) :=
    { toFun := toFun
      invFun := invFun
      left_inv := by intro M; apply Prod.ext <;> apply Subtype.ext <;> rfl
      right_inv := by intro M; apply Subtype.ext; rfl
      map_add' := by intro M N; apply Subtype.ext; rfl
      map_smul' := by intro a M; apply Subtype.ext; rfl }
  exact ⟨e,fun _ _ _ => rfl⟩

/-- The paired nominal matrix domain has exactly the product cardinality. -/
theorem sum_zero_row_product_card {I E F : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup F] [Module (ZMod 2) F]
    [Fintype (sumZeroRowSpace (I := I) (E := E))] [Fintype (sumZeroRowSpace (I := I) (E := F))]
    [Fintype (sumZeroRowSpace (I := I) (E := E × F))] :
    Fintype.card (sumZeroRowSpace (I := I) (E := E × F)) =
      Fintype.card (sumZeroRowSpace (I := I) (E := E))*Fintype.card (sumZeroRowSpace (I := I) (E := F)) := by
  obtain ⟨e,_⟩ := exists_sum_zero_row_product_equiv (I := I) (E := E) (F := F)
  simpa only [Fintype.card_prod] using (Fintype.card_congr e.toEquiv).symm

/-- A genuine pair chart transfers its physical atom upper bound to the
joint incidence event with exactly the squared nominal denominator. -/
theorem physical_pair_chart_atom_bound {Ω A B : Type*} [Fintype A] [Fintype B]
    (e : (A × A) ≃ B) (S : Finset Ω) (f g : Ω → A) (M : ℝ)
    (hbound : ∀ b, ((S.filter (fun ω => e (f ω,g ω) = b)).card : ℝ)/S.card ≤ M/Fintype.card B)
    (a a' : A) :
    ((S.filter (fun ω => f ω = a ∧ g ω = a')).card : ℝ)/S.card ≤ M/(Fintype.card A : ℝ)^2 := by
  classical
  have hs : S.filter (fun ω => e (f ω,g ω) = e (a,a')) = S.filter (fun ω => f ω = a ∧ g ω = a') := by
    ext ω
    simp only [Finset.mem_filter,e.injective.eq_iff,Prod.mk.injEq]
  have hc : (Fintype.card B : ℝ) = (Fintype.card A : ℝ)^2 := by
    have hh := Fintype.card_congr e
    simp only [Fintype.card_prod] at hh
    exact_mod_cast (by simpa only [pow_two] using hh.symm)
  have hh := hbound (e (a,a'))
  rw [hs,hc] at hh
  exact hh
end BinaryAdjacencyRank
