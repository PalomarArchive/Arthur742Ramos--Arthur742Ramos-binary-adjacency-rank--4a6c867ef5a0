module

public import BinaryAdjacencyRank.TraceCellBounds
public import BinaryAdjacencyRank.ProtectedExtension
public import BinaryAdjacencyRank.BankFourierTransfer

public section
open scoped Classical BigOperators Pointwise
namespace BinaryAdjacencyRank

/-- The relative mass expansion gives a concrete lower bound on the number
of physical candidates, before any repeated labels are removed. -/
theorem traceCell_card_lower {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (α : Module.Dual (ZMod 2) D) (ε : ℝ)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤ ε) :
    (1 - ε) * (X.card : ℝ) ≤ Fintype.card D * (traceCell f X D α).card := by
  have hN : (0 : ℝ) < X.card := by exact_mod_cast hX.card_pos
  have hl := (abs_le.mp hmass).1
  have hh : 1 - ε ≤ (Fintype.card D : ℝ) * (traceCell f X D α).card / X.card := by
    linarith only [hl]
  exact (le_div_iff₀ hN).mp hh

/-- Conditioning on a trace cell costs at most |D|/(1-ε) in every
physical restriction estimate. This is the finite coset-mass input for
convolution flattening. -/
theorem traceCell_restriction_fraction_le {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (α : Module.Dual (ZMod 2) D) (ε M : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤ ε)
    (p : V → Prop) [DecidablePred p]
    (hp : ((X.filter p).card : ℝ) / X.card ≤ M) :
    (((traceCell f X D α).filter p).card : ℝ) / (traceCell f X D α).card ≤
      (Fintype.card D : ℝ) / (1 - ε) * M := by
  have hsub : traceCell f X D α ⊆ X := fun v hv => (mem_traceCell f X D α v).mp hv |>.1
  apply bank_restriction_fraction_le X (traceCell f X D α) hX hsub
    ((Fintype.card D : ℝ) / (1 - ε)) M hM
  · have hl := traceCell_card_lower f X hX D α ε hmass
    have hden : 0 < 1 - ε := by linarith only [hε]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hden).mpr (by nlinarith only [hl])
  · exact hp

/-- Bounded physical fibers give the exact atom bound for every trace cell. -/
theorem traceCell_atom_bound {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (α : Module.Dual (ZMod 2) D) (hT : (traceCell f X D α).Nonempty)
    (M : ℕ) (hfiber : ∀ x, (X.filter (fun v => f v = x)).card ≤ M) (x : E) :
    (((traceCell f X D α).filter (fun v => f v = x)).card : ℝ) /
      (traceCell f X D α).card ≤ (M : ℝ) / (traceCell f X D α).card := by
  have hsub : traceCell f X D α ⊆ X := fun v hv => (mem_traceCell f X D α v).mp hv |>.1
  have hc := (Finset.card_le_card (Finset.filter_subset_filter (fun v => f v = x) hsub)).trans
    (hfiber x)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- The spectrum-plus-protected-span exception occupies at most
M |D| |S| physical positions in a trace cell, including repeated labels. -/
theorem traceCell_exception_count {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V)
    (D : Submodule (ZMod 2) E) [Fintype D] (S : Finset E)
    (M : ℕ) (hfiber : ∀ x, (X.filter (fun v => f v = x)).card ≤ M) :
    (X.filter (fun v => f v ∈ (Finset.univ.image (Subtype.val : D → E)) + S)).card ≤
      M * (Fintype.card D * S.card) := by
  let B := (Finset.univ.image (Subtype.val : D → E)) + S
  have hcount := Finset.sum_card_fiberwise_eq_card_filter X B f
  have hB : B.card ≤ Fintype.card D * S.card := by
    calc
      _ ≤ (Finset.univ.image (Subtype.val : D → E)).card * S.card := Finset.card_add_le
      _ = _ := by rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
  calc
    _ = ∑ x ∈ B, (X.filter (fun v => f v = x)).card := hcount.symm
    _ ≤ ∑ _ ∈ B, M := Finset.sum_le_sum (fun x _ => hfiber x)
    _ = M * B.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left M hB

end BinaryAdjacencyRank
