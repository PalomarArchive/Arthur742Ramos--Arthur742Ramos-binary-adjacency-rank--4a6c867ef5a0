module
public import BinaryAdjacencyRank.TerminalSubclass
public import BinaryAdjacencyRank.FiniteTerminalPeeling
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A uniform registered-dimension bound produces a disjoint terminal
family covering the whole class except a remainder of mass below q;
every retained terminal class has the same explicit positive mass bound. -/
theorem exists_terminal_registered_cover {Ω V E : Type*} [DecidableEq Ω]
    [AddCommGroup V] [Module (ZMod 2) V] [Module.Finite (ZMod 2) V]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Ω → ℝ) (F : Ω → V →ₗ[ZMod 2] E)
    (α q : ℝ) (hα : 0 < α) (hαone : α ≤ 1) (hq : 0 < q) (N : ℕ)
    (hlimit : ∀ (T : Finset Ω) (K : Submodule (ZMod 2) V) (g : V →ₗ[ZMod 2] E),
      (∀ ω ∈ T, ∀ v ∈ K, F ω v = g v) →
      α ^ Module.finrank (ZMod 2) K * q ≤ (∑ x ∈ T, μ x) →
      Module.finrank (ZMod 2) K ≤ N)
    (S : Finset Ω) :
    ∃ (R : Finset Ω)
      (L : List ((Submodule (ZMod 2) V × (V →ₗ[ZMod 2] E)) × Finset Ω)),
      R ⊆ S ∧ (∑ x ∈ R, μ x) < q ∧
      (∀ t ∈ L, t.2 ⊆ S ∧
        (∀ ω ∈ t.2, ∀ v ∈ t.1.1, F ω v = t.1.2 v) ∧
        Module.finrank (ZMod 2) t.1.1 ≤ N ∧
        (∀ c ∉ t.1.1, ∀ a, (∑ x ∈ t.2.filter (fun x => F x c = a), μ x) ≤ α * ∑ x ∈ t.2, μ x) ∧
        α ^ N * q ≤ ∑ x ∈ t.2, μ x) ∧
      L.Pairwise (fun t u => Disjoint t.2 u.2) ∧
      (∀ t ∈ L, Disjoint R t.2) ∧
      ∀ x ∈ S, x ∈ R ∨ ∃ t ∈ L, x ∈ t.2 := by
  classical
  let P : (Submodule (ZMod 2) V × (V →ₗ[ZMod 2] E)) → Finset Ω → Prop := fun c T =>
    (∀ ω ∈ T, ∀ v ∈ c.1, F ω v = c.2 v) ∧ Module.finrank (ZMod 2) c.1 ≤ N ∧
      ∀ v ∉ c.1, ∀ a, (∑ x ∈ T.filter (fun x => F x v = a), μ x) ≤ α * ∑ x ∈ T, μ x
  have hfind (A : Finset Ω) (_hA : A ⊆ S) (hmass : q ≤ ∑ x ∈ A, μ x) :
      ∃ (c : Submodule (ZMod 2) V × (V →ₗ[ZMod 2] E)) (T : Finset Ω),
        T ⊆ A ∧ P c T ∧ α ^ N * q ≤ ∑ x ∈ T, μ x := by
    have hpos : 0 < ∑ x ∈ A, μ x := hq.trans_le hmass
    have hreg₀ : ∀ ω ∈ A, ∀ v ∈ (⊥ : Submodule (ZMod 2) V), F ω v = (0 : V →ₗ[ZMod 2] E) v := by
      intro ω _ v hv
      have hv₀ : v = 0 := by simpa using hv
      rw [hv₀, map_zero]
      rfl
    obtain ⟨T, K, g, hT, _, hreg, hm, hflat⟩ :=
      exists_terminal_registered_subclass μ F α hα ⊥ A 0 hpos hreg₀
    simp only [finrank_bot, Nat.sub_zero] at hm
    have hprofile : α ^ Module.finrank (ZMod 2) K * q ≤ ∑ x ∈ T, μ x :=
      (mul_le_mul_of_nonneg_left hmass (pow_nonneg hα.le _)).trans hm
    have hdim := hlimit T K g hreg hprofile
    have hpow : α ^ N ≤ α ^ Module.finrank (ZMod 2) K := pow_le_pow_of_le_one hα.le hαone hdim
    exact ⟨(K, g), T, hT, ⟨hreg, hdim, hflat⟩,
      (mul_le_mul_of_nonneg_right hpow hq.le).trans hprofile⟩
  obtain ⟨R, L, hR, hsmall, hdata, hpair, hdisj, hcover⟩ :=
    finite_terminal_class_peeling μ q (α ^ N * q) (mul_pos (pow_pos hα _) hq) P S hfind
  refine ⟨R, L, hR, hsmall, ?_, hpair, hdisj, hcover⟩
  intro t ht
  simpa only [P, and_assoc] using hdata t ht
end BinaryAdjacencyRank
