module
public import BinaryAdjacencyRank.MomentConditionalMarginal
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The actual uniform physical tuple law conditioned on its sum has
an exposed block marginal within 1±4 epsilon of its uniform product law.
The unexposed completion uses moments and a gap rather than dual size. -/
theorem moment_uniform_conditioned_block_marginal {A I J E : Type*}
    [Fintype A] [Nonempty A] [Fintype I] [Nonempty I] [Fintype J]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype (Module.Dual (ZMod 2) E)]
    {X : I ⊕ J → Type*} [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (f : ∀ i, X i → E) (E₀ g ε : ℝ)
    (hmoment : ∀ i : I, ∑ L : Module.Dual (ZMod 2) E,
      |(∑ x : X (.inl i), binarySign (L (f (.inl i) x))) / Fintype.card (X (.inl i))|^
        Fintype.card I ≤ Real.exp E₀)
    (hgap : ∀ j : J, ∀ L : Module.Dual (ZMod 2) E, L ≠ 0 →
      |(∑ x : X (.inr j), binarySign (L (f (.inr j) x))) / Fintype.card (X (.inr j))| ≤ Real.exp (-g))
    (hε : 0 ≤ ε) (hεhalf : ε ≤ 1/2) (hmix : Real.exp (E₀-g*Fintype.card J) ≤ ε)
    (target : A → E) :
    let T := Finset.univ.filter (fun xy : A × (∀ i, X i) => ∑ i, f i (xy.2 i) = target xy.1)
    T.Nonempty ∧ ∀ x : A,
      (1-4*ε)/(Fintype.card A : ℝ) ≤
        ((Finset.univ.filter (fun y : (∀ i, X i) => ∑ i, f i (y i) = target x)).card : ℝ)/T.card ∧
      ((Finset.univ.filter (fun y : (∀ i, X i) => ∑ i, f i (y i) = target x)).card : ℝ)/T.card ≤
        (1+4*ε)/(Fintype.card A : ℝ) := by
  classical
  let Y := (∀ i, X i)
  let μ : A → ℝ := fun _ => 1/(Fintype.card A : ℝ)
  have hμ : ∀ x, 0 ≤ μ x := by intro x; dsimp [μ]; positivity
  have hmass : (∑ x : A, μ x) = 1 := by
    simp only [μ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
  obtain ⟨hZ,_,_,hpoint⟩ := moment_completion_conditioned_marginal μ hμ hmass f E₀ g
    hmoment hgap ε hε hεhalf hmix target
  let P : A × Y → Prop := fun xy => (∑ i, f i (xy.2 i)) = target xy.1
  let T := Finset.univ.filter P
  let N : ℝ := (Fintype.card A : ℝ)*Fintype.card Y
  let Z := ∑ xy : A × Y, if P xy then μ xy.1*(1/(Fintype.card Y : ℝ)) else 0
  change 0 < Z at hZ
  have hN : 0 < N := by dsimp [N]; positivity
  have hZeq : Z = (T.card : ℝ)/N := by
    calc
      _ = ∑ xy : A × Y, if P xy then 1/N else 0 := by
        apply Finset.sum_congr rfl
        intro xy _
        split_ifs <;> dsimp [μ,N] <;> ring
      _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; ring
  have hT : T.Nonempty := by
    have hh : (0:ℝ) < T.card := by
      rw [hZeq] at hZ
      exact ((div_pos_iff.mp hZ).resolve_right (by intro h; exact (Nat.cast_nonneg _).not_gt h.1)).1
    exact Finset.card_pos.mp (by exact_mod_cast hh)
  change T.Nonempty ∧ _
  refine ⟨hT,?_⟩
  intro x
  have hnum : (∑ y : Y, if P (x,y) then μ x*(1/(Fintype.card Y : ℝ)) else 0) =
      ((Finset.univ.filter (fun y : Y => P (x,y))).card : ℝ)/N := by
    calc
      _ = ∑ y : Y, if P (x,y) then 1/N else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        split_ifs <;> dsimp [μ,N] <;> ring
      _ = _ := by rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; ring
  have hid : (∑ y : Y, if P (x,y) then μ x*(1/(Fintype.card Y : ℝ)) else 0)/Z =
      ((Finset.univ.filter (fun y : Y => P (x,y))).card : ℝ)/T.card := by
    rw [hnum,hZeq]
    field_simp
  have hx := hpoint x
  change (1-4*ε)*μ x ≤ (∑ y : Y, if P (x,y) then μ x*(1/(Fintype.card Y : ℝ)) else 0)/Z ∧
    (∑ y : Y, if P (x,y) then μ x*(1/(Fintype.card Y : ℝ)) else 0)/Z ≤ (1+4*ε)*μ x at hx
  rw [hid] at hx
  dsimp only [μ] at hx
  simpa only [μ,P,T,Y,div_eq_mul_inv,one_mul] using hx
end BinaryAdjacencyRank
