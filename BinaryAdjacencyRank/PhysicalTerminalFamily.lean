module
public import BinaryAdjacencyRank.TerminalClassCover
public import BinaryAdjacencyRank.RegisteredRefinementDepth
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- The physical terminal-family theorem: except for a relative r^-10
remainder, a record class partitions into disjoint positive terminal classes
with O(r log(r)/z) registered dimension, exp(-O(r log(r))) mass, and the
source unregistered atom bound. -/
theorem exists_physical_terminal_packet_family (m : ℕ) {Ω E : Type*}
    [Fintype Ω] [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (C u z r : ℝ) (hC : 0 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10 * Real.log r ≤ u * z / 4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u * z))
    (S : Finset (Fin m → Ω))
    (hS : Real.exp (-C * r * Real.log r) ≤ ∑ ω ∈ S, ∏ j, μ j (ω j)) :
    ∃ F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E,
      (∀ ω c, F ω c = ∑ j, c j • f j (ω j)) ∧
      ∃ (R : Finset (Fin m → Ω))
        (L : List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
          ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
        R ⊆ S ∧ (∑ ω ∈ R, ∏ j, μ j (ω j)) ≤
          Real.exp (-10 * Real.log r) * (∑ ω ∈ S, ∏ j, μ j (ω j)) ∧
        (∀ t ∈ L, t.2 ⊆ S ∧
          (∀ ω ∈ t.2, ∀ c ∈ t.1.1, F ω c = t.1.2 c) ∧
          (Module.finrank (ZMod 2) t.1.1 : ℝ) ≤ (2 * (C + 10) * r * Real.log r) / (u * z) ∧
          (∀ c ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω c = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u * z / 8) * (∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3 * (C + 10) * r * Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        L.Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L, Disjoint R t.2) ∧
        ∀ ω ∈ S, ω ∈ R ∨ ∃ t ∈ L, ω ∈ t.2 := by
  classical
  obtain ⟨F, hF⟩ := exists_packet_combination_maps m f
  refine ⟨F, hF, ?_⟩
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  let C' := C + 10
  let α := Real.exp (-(10 * Real.log r + u * z / 8))
  let q := Real.exp (-C' * r * Real.log r)
  let d := (2 * C' * r * Real.log r) / (u * z)
  let N := ⌊d⌋₊
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hC' : 10 ≤ C' := by dsimp [C']; linarith only [hC]
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hN : (N : ℝ) ≤ d := Nat.floor_le hd
  have hα : 0 < α := Real.exp_pos _
  have hαone : α ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [hlog, mul_pos hu hz])
  have hq : 0 < q := Real.exp_pos _
  have hτ : Real.exp (-10 * Real.log r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hlog])
  have hαsource : α ≤ Real.exp (-u * z / 8) := by
    apply Real.exp_le_exp.mpr
    linarith only [hlog]
  have hw (ω : Fin m → Ω) : 0 ≤ w ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hlimit (T : Finset (Fin m → Ω)) (K : Submodule (ZMod 2) (Fin m → ZMod 2))
      (g : (Fin m → ZMod 2) →ₗ[ZMod 2] E)
      (hreg : ∀ ω ∈ T, ∀ c ∈ K, F ω c = g c)
      (hprofile : α ^ Module.finrank (ZMod 2) K * q ≤ ∑ ω ∈ T, w ω) :
      Module.finrank (ZMod 2) K ≤ N := by
    have hreg' : ∀ ω ∈ T, ∀ c ∈ K, (∑ j, c j • f j (ω j)) = g c := by
      intro ω hω c hc
      rw [← hF ω c]
      exact hreg ω hω c hc
    have hnode : Real.exp (-C' * r * Real.log r) *
        Real.exp (-(10 * Real.log r + u * z / 8)) ^ Module.finrank (ZMod 2) K ≤
          ∑ ω ∈ T, ∏ j, μ j (ω j) := by
      change q * α ^ Module.finrank (ZMod 2) K ≤ _
      exact (mul_comm _ _).le.trans hprofile
    have hrank := registered_class_refinement_depth_bound m μ hμ hmass f C' u z r hu hz
      hbound K T g hreg' hscale hnode
    exact Nat.le_floor hrank
  obtain ⟨R, L, hR, hsmall, hdata, hpair, hdisj, hcover⟩ :=
    exists_terminal_registered_cover w F α q hα hαone hq N hlimit S
  have hqS : q ≤ Real.exp (-10 * Real.log r) * (∑ ω ∈ S, w ω) := by
    have hrr := mul_le_mul_of_nonneg_right hr hlog
    have hqρ : q ≤ Real.exp (-10 * Real.log r) * Real.exp (-C * r * Real.log r) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      dsimp [q, C']
      nlinarith only [hrr]
    exact hqρ.trans (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le)
  have hmin : Real.exp (-3 * C' * r * Real.log r) ≤ α ^ N * q := by
    apply terminal_class_mass_lower_bound C' u z r (α ^ N * q) N hC' hr hu hz hscale hN
    change Real.exp (-10 * Real.log r) * (q * α ^ N) ≤ α ^ N * q
    rw [mul_comm q (α ^ N)]
    exact mul_le_of_le_one_left (by positivity) hτ
  refine ⟨R, L, hR, hsmall.le.trans hqS, ?_, hpair, hdisj, hcover⟩
  intro t ht
  obtain ⟨htS, htreg, htdim, htflat, htmass⟩ := hdata t ht
  refine ⟨htS, htreg, le_trans (by exact_mod_cast htdim) hN, ?_, hmin.trans htmass⟩
  intro c hc a
  exact (htflat c hc a).trans (mul_le_mul_of_nonneg_right hαsource
    (Finset.sum_nonneg (fun ω _ => hw ω)))
end BinaryAdjacencyRank
