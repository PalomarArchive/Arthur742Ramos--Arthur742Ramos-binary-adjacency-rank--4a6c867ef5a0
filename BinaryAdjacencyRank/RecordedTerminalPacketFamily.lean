module
public import BinaryAdjacencyRank.PhysicalTerminalFamily
public import BinaryAdjacencyRank.FibreDiscard
public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The physical terminal construction works simultaneously inside all
actual record fibres. Tiny records and all refinement remainders together
cost at most twice r^-10, while every terminal class retains its record. -/
theorem exists_recorded_terminal_packet_family (m : ℕ) {Ω E Rec : Type*}
    [Fintype Ω] [DecidableEq Ω] [Fintype Rec] [DecidableEq Rec] [Nonempty Rec]
    [AddCommGroup E] [Module (ZMod 2) E]
    (μ : Fin m → Ω → ℝ) (hμ : ∀ j x, 0 ≤ μ j x)
    (hmass : ∀ j, (∑ x, μ j x) = 1) (f : Fin m → Ω → E)
    (F : (Fin m → Ω) → (Fin m → ZMod 2) →ₗ[ZMod 2] E)
    (hF : ∀ ω c, F ω c = ∑ j, c j • f j (ω j))
    (C u z r : ℝ) (hC : 0 ≤ C) (hr : 1 ≤ r) (hu : 0 < u) (hz : 0 < z)
    (hscale : 10*Real.log r ≤ u*z/4)
    (hbound : ∀ j a, (∑ x : Ω, if f j x = a then μ j x else 0) ≤ Real.exp (-u*z))
    (A : Finset (Fin m → Ω)) (rec : (Fin m → Ω) → Rec)
    (hAmass : (∑ ω ∈ A, ∏ j, μ j (ω j)) ≤ 1)
    (hcount : (Fintype.card Rec:ℝ) ≤ Real.exp (C*r*Real.log r)) :
    ∃ (R : Rec → Finset (Fin m → Ω))
      (L : Rec → List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ c : Rec, ∑ ω ∈ R c, ∏ j, μ j (ω j)) ≤ 2*Real.exp (-10*Real.log r) ∧
      ∀ c : Rec,
        R c ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ t ∈ L c, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
          (∀ ω ∈ t.2, ∀ w ∈ t.1.1, F ω w = t.1.2 w) ∧
          (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C+20)*r*Real.log r/(u*z) ∧
          (∀ w ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω w = a), ∏ j, μ j (ω j)) ≤
            Real.exp (-u*z/8)*(∑ ω ∈ t.2, ∏ j, μ j (ω j))) ∧
          Real.exp (-3*(C+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, ∏ j, μ j (ω j)) ∧
        (L c).Pairwise (fun t v => Disjoint t.2 v.2) ∧
        (∀ t ∈ L c, Disjoint (R c) t.2) ∧
        ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ R c ∨ ∃ t ∈ L c, ω ∈ t.2 := by
  classical
  let w : (Fin m → Ω) → ℝ := fun ω => ∏ j, μ j (ω j)
  let δ := Real.exp (-10*Real.log r)
  let τ := δ/(Fintype.card Rec:ℝ)
  have hδ : 0 < δ := Real.exp_pos _
  have hQ : (0:ℝ) < Fintype.card Rec := by exact_mod_cast Fintype.card_pos
  have hτ : 0 < τ := div_pos hδ hQ
  have hw (ω : Fin m → Ω) : 0 ≤ w ω := Finset.prod_nonneg (fun j _ => hμ j (ω j))
  have hlog := Real.log_nonneg hr
  have hthreshold : Real.exp (-(C+10)*r*Real.log r) ≤ τ := by
    apply (le_div_iff₀ hQ).mpr
    calc
      _ ≤ Real.exp (-(C+10)*r*Real.log r)*Real.exp (C*r*Real.log r) :=
        mul_le_mul_of_nonneg_left hcount (Real.exp_pos _).le
      _ = Real.exp (-10*r*Real.log r) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ δ := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hr hlog
        nlinarith only [hh])
  have hconst : (C+10)+10 = C+20 := by ring
  have hclass (c : Rec) : ∃ (Rc : Finset (Fin m → Ω))
      (Lc : List ((Submodule (ZMod 2) (Fin m → ZMod 2) ×
        ((Fin m → ZMod 2) →ₗ[ZMod 2] E)) × Finset (Fin m → Ω))),
      (∑ ω ∈ Rc, w ω) ≤ δ*(∑ ω ∈ A.filter (fun ω => rec ω = c), w ω)+τ ∧
      Rc ⊆ A.filter (fun ω => rec ω = c) ∧
      (∀ t ∈ Lc, t.2 ⊆ A.filter (fun ω => rec ω = c) ∧
        (∀ ω ∈ t.2, ∀ v ∈ t.1.1, F ω v = t.1.2 v) ∧
        (Module.finrank (ZMod 2) t.1.1:ℝ) ≤ 2*(C+20)*r*Real.log r/(u*z) ∧
        (∀ v ∉ t.1.1, ∀ a, (∑ ω ∈ t.2.filter (fun ω => F ω v = a), w ω) ≤
          Real.exp (-u*z/8)*(∑ ω ∈ t.2, w ω)) ∧
        Real.exp (-3*(C+20)*r*Real.log r) ≤ ∑ ω ∈ t.2, w ω) ∧
      Lc.Pairwise (fun t v => Disjoint t.2 v.2) ∧
      (∀ t ∈ Lc, Disjoint Rc t.2) ∧
      ∀ ω ∈ A.filter (fun ω => rec ω = c), ω ∈ Rc ∨ ∃ t ∈ Lc, ω ∈ t.2 := by
    by_cases hc : τ ≤ ∑ ω ∈ A.filter (fun ω => rec ω = c), w ω
    · obtain ⟨F',hF',Rc,Lc,hRsub,hRmass,hdata,hpair,hdisj,hcover⟩ :=
        exists_physical_terminal_packet_family m μ hμ hmass f (C+10) u z r
          (by linarith only [hC]) hr hu hz hscale hbound (A.filter (fun ω => rec ω = c)) (hthreshold.trans hc)
      have hEq : F' = F := by
        funext ω
        apply LinearMap.ext
        intro v
        rw [hF',hF]
      subst F'
      refine ⟨Rc,Lc,?_,hRsub,?_,hpair,hdisj,hcover⟩
      · exact hRmass.trans (by dsimp only [δ,w]; linarith only [hτ])
      · simpa only [hconst] using hdata
    · refine ⟨A.filter (fun ω => rec ω = c),[],?_,Finset.Subset.refl _,by simp,by simp,by simp,?_⟩
      · have hn : 0 ≤ δ*(∑ ω ∈ A.filter (fun ω => rec ω = c), w ω) :=
          mul_nonneg hδ.le (Finset.sum_nonneg (fun ω _ => hw ω))
        linarith only [lt_of_not_ge hc,hn]
      · intro ω hω
        exact Or.inl hω
  choose R L hR using hclass
  have hsum := Finset.sum_le_sum (s := (Finset.univ:Finset Rec)) (fun c _ => (hR c).1)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_fiberwise A rec w,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  have hQτ : (Fintype.card Rec:ℝ)*τ = δ := by dsimp [τ]; field_simp
  rw [hQτ] at hsum
  have htotal := mul_le_mul_of_nonneg_left hAmass hδ.le
  refine ⟨R,L,?_,fun c => (hR c).2⟩
  dsimp only [w,δ] at hsum htotal ⊢
  linarith only [hsum,htotal]
end BinaryAdjacencyRank
