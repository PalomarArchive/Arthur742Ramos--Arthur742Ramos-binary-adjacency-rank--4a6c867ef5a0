module
public import BinaryAdjacencyRank.WeightSphereCounts
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Binary words are exactly their sets of one coordinates. -/
theorem exists_binary_word_support_equiv {I : Type*} [Fintype I] [DecidableEq I] :
    ∃ e : (I → ZMod 2) ≃ Finset I,
      ∀ x, e x = Finset.univ.filter (fun i => x i = 1) := by
  classical
  have hbits (a : ZMod 2) : a = 0 ∨ a = 1 := by
    have ha := ZMod.val_lt a
    have hv : a.val = 0 ∨ a.val = 1 := by omega
    exact hv.imp (ZMod.val_eq_zero a).mp ((ZMod.val_eq_one (by norm_num) a).mp)
  refine ⟨{ toFun := fun x => Finset.univ.filter (fun i => x i = 1)
            invFun := fun s i => if i ∈ s then 1 else 0
            left_inv := ?_
            right_inv := ?_ }, fun _ => rfl⟩
  · intro x
    funext i
    rcases hbits (x i) with h | h <;> simp [h]
  · intro s
    ext i
    by_cases h : i ∈ s <;> simp [h]

/-- The binary weight-k sphere has exactly the binomial cardinality. -/
theorem binary_word_sphere_card {I : Type*} [Fintype I] [DecidableEq I] (k : ℕ) :
    (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).card = (Fintype.card I).choose k := by
  classical
  obtain ⟨e, he⟩ := exists_binary_word_support_equiv (I := I)
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  have hB : B.image e = (Finset.univ : Finset I).powersetCard k := by
    ext s
    simp only [Finset.mem_image, B, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_powersetCard, Finset.subset_univ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [he]
      exact hx
    · intro hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      rw [← he, e.apply_symm_apply]
      exact hs
  calc
    _ = (B.image e).card := (Finset.card_image_of_injective B e.injective).symm
    _ = _ := by rw [hB, Finset.card_powersetCard, Finset.card_univ]

/-- The identical Bernoulli product weight depends only on word weight. -/
theorem binary_word_bernoulli_weight {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (x : I → ZMod 2) :
    (∏ i : I, if x i = 1 then p else 1 - p) =
      p ^ (Finset.univ.filter (fun i => x i = 1)).card *
        (1 - p) ^ (Fintype.card I - (Finset.univ.filter (fun i => x i = 1)).card) := by
  classical
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hc := (Finset.univ : Finset I).card_filter_add_card_filter_not (fun i => x i = 1)
  rw [Finset.card_univ] at hc
  congr 2
  omega

/-- The exact probability of weight k under independent Bernoulli bits,
retaining the physical word sample space. -/
theorem binary_word_sphere_bernoulli_mass {I : Type*} [Fintype I] [DecidableEq I]
    (p : ℝ) (k : ℕ) :
    (∑ x : I → ZMod 2, if (Finset.univ.filter (fun i => x i = 1)).card = k
      then ∏ i, (if x i = 1 then p else 1 - p) else 0) =
      ((Fintype.card I).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card I - k) := by
  classical
  rw [← Finset.sum_filter]
  calc
    _ = ∑ _x ∈ Finset.univ.filter (fun x : I → ZMod 2 =>
        (Finset.univ.filter (fun i => x i = 1)).card = k), p ^ k * (1 - p) ^ (Fintype.card I - k) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [binary_word_bernoulli_weight, (Finset.mem_filter.mp hx).2]
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, binary_word_sphere_card]; ring
/-- The two binary scalar values give an exact two-point sum. -/
theorem binary_scalar_two_point_sum (a b : ℝ) :
    (∑ x : ZMod 2, if x = 1 then b else a) = a + b := by
  classical
  have hs : (Finset.univ.filter (fun x : ZMod 2 => x = 1)) = {1} := by ext x; simp
  have hc := (Finset.univ : Finset (ZMod 2)).card_filter_add_card_filter_not (fun x => x = 1)
  rw [hs, Finset.card_singleton, Finset.card_univ, ZMod.card] at hc
  have hn : (Finset.univ.filter (fun x : ZMod 2 => ¬x = 1)).card = 1 := by omega
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, hs, Finset.card_singleton, hn]
  simp only [one_smul]
  ring
end BinaryAdjacencyRank
