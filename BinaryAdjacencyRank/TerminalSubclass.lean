module
public import BinaryAdjacencyRank.RegisteredExtension
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Repeated heavy-atom restriction reaches a terminal registered subclass;
its mass loses at most one factor alpha for each added independent direction. -/
theorem terminal_subclass_rank_induction (n : ℕ) {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Ω → ℝ) (F : Ω → V →ₗ[ZMod 2] E) (α : ℝ) (hα : 0 < α)
    (K : Submodule (ZMod 2) V) (S : Finset Ω) (g : V →ₗ[ZMod 2] E)
    (hpos : 0 < ∑ x ∈ S, μ x) (hreg : ∀ ω ∈ S, ∀ v ∈ K, F ω v = g v)
    (hdef : Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) K = n) :
    ∃ (T : Finset Ω) (K' : Submodule (ZMod 2) V) (g' : V →ₗ[ZMod 2] E),
      T ⊆ S ∧ K ≤ K' ∧ (∀ ω ∈ T, ∀ v ∈ K', F ω v = g' v) ∧
      α ^ (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) K) *
        (∑ x ∈ S, μ x) ≤ ∑ x ∈ T, μ x ∧
      ∀ c ∉ K', ∀ a, (∑ x ∈ T.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ T, μ x := by
  classical
  induction n using Nat.strong_induction_on generalizing K S g with | h n ih =>
    by_cases hflat : ∀ c ∉ K, ∀ a,
        (∑ x ∈ S.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ S, μ x
    · refine ⟨S, K, g, Finset.Subset.refl _, le_rfl, hreg, ?_, hflat⟩
      simp
    push Not at hflat
    obtain ⟨c, hc, a, hheavy⟩ := hflat
    let T := S.filter (fun x => F x c = a)
    let Kc := K ⊔ Submodule.span (ZMod 2) {c}
    have hT : T ⊆ S := Finset.filter_subset _ _
    have hTpos : 0 < ∑ x ∈ T, μ x := (mul_pos hα hpos).trans hheavy
    have hTne : T.Nonempty := by
      by_contra h
      have ht : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      rw [ht, Finset.sum_empty] at hTpos
      exact lt_irrefl 0 hTpos
    obtain ⟨hdim, gc, hregc⟩ := registered_atom_child_extension F K S T hT hTne g hreg c hc a
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have hdimc : Module.finrank (ZMod 2) Kc = Module.finrank (ZMod 2) K + 1 := hdim
    have hlt : Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) Kc < n := by
      have hle := Submodule.finrank_le Kc
      omega
    obtain ⟨U, K', g', hU, hK', hreg', hmass', hflat'⟩ :=
      ih _ hlt Kc T gc hTpos hregc rfl
    refine ⟨U, K', g', hU.trans hT, le_trans le_sup_left hK', hreg', ?_, hflat'⟩
    have hex : Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) K =
        (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) Kc) + 1 := by
      have hmono := Submodule.finrank_mono hK'
      omega
    calc
      _ = α ^ (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) Kc) *
          (α * ∑ x ∈ S, μ x) := by rw [hex, pow_succ]; ring
      _ ≤ α ^ (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) Kc) *
          (∑ x ∈ T, μ x) := mul_le_mul_of_nonneg_left hheavy.le (pow_nonneg hα.le _)
      _ ≤ _ := hmass'

/-- Every positive registered class has a terminal subclass with an
explicit mass loss determined by the increase in registered dimension. -/
theorem exists_terminal_registered_subclass {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Ω → ℝ) (F : Ω → V →ₗ[ZMod 2] E) (α : ℝ) (hα : 0 < α)
    (K : Submodule (ZMod 2) V) (S : Finset Ω) (g : V →ₗ[ZMod 2] E)
    (hpos : 0 < ∑ x ∈ S, μ x) (hreg : ∀ ω ∈ S, ∀ v ∈ K, F ω v = g v) :
    ∃ (T : Finset Ω) (K' : Submodule (ZMod 2) V) (g' : V →ₗ[ZMod 2] E),
      T ⊆ S ∧ K ≤ K' ∧ (∀ ω ∈ T, ∀ v ∈ K', F ω v = g' v) ∧
      α ^ (Module.finrank (ZMod 2) K' - Module.finrank (ZMod 2) K) *
        (∑ x ∈ S, μ x) ≤ ∑ x ∈ T, μ x ∧
      ∀ c ∉ K', ∀ a, (∑ x ∈ T.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ T, μ x :=
  terminal_subclass_rank_induction _ μ F α hα K S g hpos hreg rfl
end BinaryAdjacencyRank
