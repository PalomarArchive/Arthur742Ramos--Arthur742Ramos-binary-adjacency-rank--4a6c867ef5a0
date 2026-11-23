module

public import BinaryAdjacencyRank.TraceCellCounting
public import BinaryAdjacencyRank.PhysicalMass

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A bank's affine mass estimate transfers to every coset in a translated
trace-cell parallel space, with the exact conditioning denominator. -/
theorem traceCell_translated_coset_fraction {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (α : Module.Dual (ZMod 2) D) (ε M lam : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f B D α).card / B.card - 1| ≤ ε)
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (a₀ : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f B D α, (u v : E) = f v - a₀)
    (H : Submodule (ZMod 2) D.dualCoannihilator) (a : D.dualCoannihilator) :
    (((traceCell f B D α).filter (fun v => u v - a ∈ H)).card : ℝ) /
      (traceCell f B D α).card ≤
      (Fintype.card D : ℝ) / (1 - ε) *
        (M * Real.exp (-lam * (Module.finrank (ZMod 2) D.dualCoannihilator -
          Module.finrank (ZMod 2) H : ℕ))) := by
  let W := D.dualCoannihilator
  let j := Module.finrank (ZMod 2) W - Module.finrank (ZMod 2) H
  let Q := AffineSubspace.mk' ((a : E) + a₀) (H.map W.subtype)
  have hmap (w : W) : (w : E) ∈ H.map W.subtype ↔ w ∈ H := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨z, hz, heq⟩
      exact (Subtype.ext heq : z = w) ▸ hz
    · intro hw
      exact ⟨w, hw, rfl⟩
  have hdimQ : Module.finrank (ZMod 2) Q.direction = Module.finrank (ZMod 2) H := by
    rw [AffineSubspace.direction_mk']
    exact Submodule.finrank_map_subtype_eq W H
  have hcod : j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E := by
    rw [hdimQ]
    dsimp [j]
    rw [Nat.sub_add_cancel (Submodule.finrank_le H)]
    exact Submodule.finrank_le W
  have hp := hbank Q j hcod
  have hc := traceCell_restriction_fraction_le f B hB D α ε (M * Real.exp (-lam * j)) hε
    (mul_nonneg hM (Real.exp_pos _).le) hmass (fun v => f v ∈ Q) hp
  have hf : (traceCell f B D α).filter (fun v => f v ∈ Q) =
      (traceCell f B D α).filter (fun v => u v - a ∈ H) := by
    apply Finset.filter_congr
    intro v hv
    change f v - ((a : E) + a₀) ∈ H.map W.subtype ↔ u v - a ∈ H
    have heq : f v - ((a : E) + a₀) = ((u v - a : W) : E) := by
      simp only [Submodule.coe_sub, hu v hv]
      abel
    rw [heq, hmap]
  simpa only [hf] using hc

/-- The actual translated empirical law has the exponential subspace-coset
mass bound required by convolution flattening. -/
theorem traceCell_translated_law_coset_mass {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (B : Finset V) (hB : B.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D] [Fintype D.dualCoannihilator]
    (α : Module.Dual (ZMod 2) D) (ε M lam b : ℝ) (hε : ε < 1) (hM : 0 ≤ M)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f B D α).card / B.card - 1| ≤ ε)
    (hbank : ∀ (Q : AffineSubspace (ZMod 2) E) (j : ℕ),
      j + Module.finrank (ZMod 2) Q.direction ≤ Module.finrank (ZMod 2) E →
      ((B.filter (fun v => f v ∈ Q)).card : ℝ) / B.card ≤ M * Real.exp (-lam * j))
    (hbudget : (Fintype.card D : ℝ) / (1 - ε) * M ≤ Real.exp b)
    (a₀ : E) (u : V → D.dualCoannihilator)
    (hu : ∀ v ∈ traceCell f B D α, (u v : E) = f v - a₀)
    (H : Submodule (ZMod 2) D.dualCoannihilator) (a : D.dualCoannihilator) :
    (∑ x : D.dualCoannihilator, if x - a ∈ H then physicalBinaryLaw u (traceCell f B D α) x else 0) ≤
      Real.exp (b - lam * (Module.finrank (ZMod 2) D.dualCoannihilator - Module.finrank (ZMod 2) H : ℕ)) := by
  rw [physicalBinaryLaw_event_mass]
  have h := traceCell_translated_coset_fraction f B hB D α ε M lam hε hM hmass hbank a₀ u hu H a
  apply h.trans
  calc
    _ = ((Fintype.card D : ℝ) / (1 - ε) * M) *
        Real.exp (-lam * (Module.finrank (ZMod 2) D.dualCoannihilator - Module.finrank (ZMod 2) H : ℕ)) := by ring
    _ ≤ Real.exp b * Real.exp (-lam *
        (Module.finrank (ZMod 2) D.dualCoannihilator - Module.finrank (ZMod 2) H : ℕ)) :=
      mul_le_mul_of_nonneg_right hbudget (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end BinaryAdjacencyRank
