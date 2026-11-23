module

public import BinaryAdjacencyRank.TraceCells

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A protected trace cell has its expected physical mass up to |D|δ, when
all coefficients outside S have magnitude at most δ. -/
theorem traceCell_mass_error {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ L ∉ S, |binaryFourier f X L| ≤ δ) :
    |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤
      Fintype.card D * δ := by
  rw [traceCell_mass_expansion]
  let g := fun h : D => binarySign (α h) * binaryFourier f X h.val
  have hg₀ : g 0 = 1 := by simp [g, binarySign, binaryFourier_zero f X hX]
  have herr (h : D) : |g h - (if h = 0 then 1 else 0)| ≤ δ := by
    by_cases hh : h = 0
    · subst h
      simpa only [hg₀, ite_true, sub_self, abs_zero] using hδ
    · have hval : (h : Module.Dual (ZMod 2) E) ≠ 0 := fun hzero => hh (Subtype.ext hzero)
      have hnot := protected_nonzero_not_mem D S hD hS h.val h.property hval
      simpa only [g, hh, ite_false, sub_zero, abs_mul, binarySign_abs, one_mul] using hsmall h.val hnot
  have hsum : (∑ h : D, g h) - 1 = ∑ h : D, (g h - if h = 0 then 1 else 0) := by
    simp [Finset.sum_sub_distrib]
  change |(∑ h : D, g h) - 1| ≤ (Fintype.card D : ℝ) * δ
  rw [hsum]
  calc
    _ ≤ ∑ h : D, |g h - (if h = 0 then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : D, δ := Finset.sum_le_sum (fun h _ => herr h)
    _ = _ := by simp

/-- An error strictly below one forces every prescribed physical trace cell
to be nonempty. This is the positivity needed before conditioning its law. -/
theorem traceCell_nonempty_of_mass_error {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) (ε : ℝ) (hε : ε < 1)
    (hmass : |(Fintype.card D : ℝ) * (traceCell f X D α).card / X.card - 1| ≤ ε) :
    (traceCell f X D α).Nonempty := by
  by_contra h
  have hz := Finset.not_nonempty_iff_eq_empty.mp h
  rw [hz] at hmass
  norm_num at hmass
  linarith

/-- Exact Fourier transform of the conditional physical law as a quotient
of the shifted character sum by the trace-cell mass expansion. -/
theorem traceCell_fourier_ratio {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    [Fintype D] (α : Module.Dual (ZMod 2) D) (hcell : (traceCell f X D α).Nonempty)
    (L : Module.Dual (ZMod 2) E) :
    binaryFourier f (traceCell f X D α) L =
      (∑ h : D, binarySign (α h) * binaryFourier f X (L + h.val)) /
        (∑ h : D, binarySign (α h) * binaryFourier f X h.val) := by
  have hsub : traceCell f X D α ⊆ X := fun v hv => (mem_traceCell f X D α v).mp hv |>.1
  have hX : X.Nonempty := hcell.mono hsub
  have hN : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  have hC : ((traceCell f X D α).card : ℝ) ≠ 0 := by exact_mod_cast hcell.card_ne_zero
  have hD : (Fintype.card D : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [← traceCell_fourier_numerator, ← traceCell_mass_expansion]
  change (∑ v ∈ traceCell f X D α, binarySign (L (f v))) / (traceCell f X D α).card = _
  field_simp

/-- Conditional Fourier coefficients outside S+D are small. The hypothesis
on the translates spells out nonmembership in S+D without deduplicating any
physical positions. -/
theorem traceCell_fourier_small {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (δ : ℝ) (hδ : 0 ≤ δ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (L : Module.Dual (ZMod 2) E) (hL : ∀ h : D, L + h.val ∉ S) :
    |binaryFourier f (traceCell f X D α) L| ≤
      ((Fintype.card D : ℝ) * δ) / (1 - (Fintype.card D : ℝ) * δ) := by
  have hmass := traceCell_mass_error f X hX D S hD hS α δ hδ hsmall
  have hcell := traceCell_nonempty_of_mass_error f X D α _ herror hmass
  rw [traceCell_mass_expansion] at hmass
  have hden : 1 - (Fintype.card D : ℝ) * δ ≤
      ∑ h : D, binarySign (α h) * binaryFourier f X h.val := by
    have := (abs_le.mp hmass).1
    linarith
  have hdenpos : 0 < ∑ h : D, binarySign (α h) * binaryFourier f X h.val := by linarith
  have hnum : |∑ h : D, binarySign (α h) * binaryFourier f X (L + h.val)| ≤
      (Fintype.card D : ℝ) * δ := by
    calc
      _ ≤ ∑ h : D, |binarySign (α h) * binaryFourier f X (L + h.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : D, δ := Finset.sum_le_sum (fun h _ => by
        simpa only [abs_mul, binarySign_abs, one_mul] using hsmall (L + h.val) (hL h))
      _ = _ := by simp
  rw [traceCell_fourier_ratio f X D α hcell L, abs_div, abs_of_pos hdenpos]
  exact div_le_div₀ (by positivity) hnum (by linarith) hden

end BinaryAdjacencyRank
