module

public import BinaryAdjacencyRank.TraceCellBounds

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A sum has at most one exceptional summand, plus a uniform error for
every position. The exception set is allowed to be empty. -/
theorem abs_sum_le_of_one_exception {I : Type*} (A T : Finset I) (hTA : T ⊆ A)
    (hT : T.card ≤ 1) (f : I → ℝ) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hexcept : ∀ i ∈ T, |f i| ≤ γ) (hsmall : ∀ i ∈ A, i ∉ T → |f i| ≤ δ) :
    |∑ i ∈ A, f i| ≤ γ + (A.card : ℝ) * δ := by
  have hpoint (i : I) (hi : i ∈ A) : |f i| ≤ (if i ∈ T then γ else 0) + δ := by
    by_cases ht : i ∈ T
    · simp only [ht, ite_true]
      exact (hexcept i ht).trans (le_add_of_nonneg_right hδ)
    · simpa only [ht, ite_false, zero_add] using hsmall i hi ht
  have hAT : A ∩ T = T := Finset.inter_eq_right.mpr hTA
  have hcard : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT
  calc
    _ ≤ ∑ i ∈ A, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ A, ((if i ∈ T then γ else 0) + δ) := Finset.sum_le_sum hpoint
    _ = (T.card : ℝ) * γ + (A.card : ℝ) * δ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, hAT, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hcard hγ]

/-- Protection allows only one shifted coefficient to lie in S. All shifts
of a form outside D remain nonzero, so the global nontrivial-character gap
also applies to that possible exception. -/
theorem protected_shifted_fourier_sum_le {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ M ≠ 0, |binaryFourier f X M| ≤ γ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (L : Module.Dual (ZMod 2) E) (hL : L ∉ D) :
    |∑ h : D, binarySign (α h) * binaryFourier f X (L + h.val)| ≤
      γ + (Fintype.card D : ℝ) * δ := by
  let T := (Finset.univ : Finset D).filter (fun h => L + h.val ∈ S)
  have hTcard : T.card ≤ 1 := Finset.card_le_one.mpr (by
    intro h hh k hk
    apply Subtype.ext
    exact protected_coset_unique D S hD L h.val k.val h.property k.property
      (Finset.mem_filter.mp hh).2 (Finset.mem_filter.mp hk).2)
  have hnonzero (h : D) : L + h.val ≠ 0 := by
    intro hz
    have heq := congrArg (fun M => M + h.val) hz
    simp only [add_assoc, ZModModule.add_self, add_zero, zero_add] at heq
    exact hL (heq ▸ h.property)
  have hh := abs_sum_le_of_one_exception Finset.univ T (Finset.filter_subset _ _) hTcard
    (fun h : D => binarySign (α h) * binaryFourier f X (L + h.val)) γ δ hγ hδ
    (fun h _ => by simpa only [abs_mul, binarySign_abs, one_mul] using hgap (L + h.val) (hnonzero h))
    (fun h _ ht => by
      have hnot : L + h.val ∉ S := fun hs => ht (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      simpa only [abs_mul, binarySign_abs, one_mul] using hsmall (L + h.val) hnot)
  simpa only [Finset.card_univ] using hh

/-- The conditional law on a protected trace cell retains an explicit gap
at every ambient form that is nontrivial on its prescribed parallel space. -/
theorem traceCell_fourier_gap {V E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (f : V → E) (X : Finset V) (hX : X.Nonempty)
    (D : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)) [Fintype D]
    (S : Finset (Module.Dual (ZMod 2) E)) (hD : IsProtected D S) (hS : 0 ∈ S)
    (α : Module.Dual (ZMod 2) D) (γ δ : ℝ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hgap : ∀ M ≠ 0, |binaryFourier f X M| ≤ γ)
    (hsmall : ∀ M ∉ S, |binaryFourier f X M| ≤ δ)
    (herror : (Fintype.card D : ℝ) * δ < 1)
    (L : Module.Dual (ZMod 2) E) (hL : L ∉ D) :
    |binaryFourier f (traceCell f X D α) L| ≤
      (γ + (Fintype.card D : ℝ) * δ) / (1 - (Fintype.card D : ℝ) * δ) := by
  have hmass := traceCell_mass_error f X hX D S hD hS α δ hδ hsmall
  have hcell := traceCell_nonempty_of_mass_error f X D α _ herror hmass
  rw [traceCell_mass_expansion] at hmass
  have hden : 1 - (Fintype.card D : ℝ) * δ ≤
      ∑ h : D, binarySign (α h) * binaryFourier f X h.val := by
    have := (abs_le.mp hmass).1
    linarith
  have hdenpos : 0 < ∑ h : D, binarySign (α h) * binaryFourier f X h.val := by linarith
  have hnum := protected_shifted_fourier_sum_le f X D S hD α γ δ hγ hδ hgap hsmall L hL
  rw [traceCell_fourier_ratio f X D α hcell L, abs_div, abs_of_pos hdenpos]
  exact div_le_div₀ (by positivity) hnum (by linarith) hden

/-- Finite numerical absorption of the trace-cell errors into a retained
spectral gap. This discharges the corresponding o(λ) comparison once the
error has been bounded by g/4. -/
theorem traceCell_gap_absorption (γ ε g : ℝ) (hg₀ : 0 ≤ g) (hg₁ : g ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ g / 4) (hγ : γ ≤ 1 - 2 * g) :
    (γ + ε) / (1 - ε) ≤ 1 - g := by
  have hden : 0 < 1 - ε := by linarith
  apply (div_le_iff₀ hden).mpr
  nlinarith only [hε₁, hγ, hg₀, hε₀, mul_nonneg hg₀ hε₀]

end BinaryAdjacencyRank
