module
public import BinaryAdjacencyRank.InjectiveReferenceMarginals
public import BinaryAdjacencyRank.SourceMomentCompletionBudget
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The source energy bound defines one normalized sum-conditioned law
and controls all its exposed marginals leaving a full group unexposed. -/
theorem source_uniform_reference_marginals {S W : Type*} [Fintype S]
    [AddCommGroup W] [Module (ZMod 2) W] [Fintype (Module.Dual (ZMod 2) W)]
    (X : S → Type*) [∀ s, Fintype (X s)] [∀ s, Nonempty (X s)]
    (raw : ∀ s, X s → W) (target : W)
    (r E lam : ℝ) (ell k : ℕ) (hL : 1 ≤ Real.log r) (hlam : 0 ≤ lam)
    (hblock : 2*(2^k) ≤ ell/2) (hell : ell ≤ Fintype.card S)
    (hbudget : E+20*Real.log r ≤ lam*(ell:ℝ)/16)
    (hmoment : ∀ s, ∑ φ : Module.Dual (ZMod 2) W,
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)|^(2*2^k) ≤ Real.exp E)
    (hgap : ∀ s, ∀ φ : Module.Dual (ZMod 2) W, φ ≠ 0 →
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ 1-lam/4) :
    (Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).Nonempty ∧
    let ν := fun c : (∀ s, X s) => if (∑ s, raw s (c s))=target then
      1/((Finset.univ.filter (fun c : ∀ s, X s => (∑ s, raw s (c s))=target)).card:ℝ) else 0
    (∑ c, ν c)=1 ∧
    ∀ {P : Type*} [Fintype P] (p : P ↪ S), ell ≤ Fintype.card S-Fintype.card P →
    ∀ ω : ∀ a, X (p a),
      (1-4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, X (p a)):ℝ)) ≤
        (∑ c, if (fun a => c (p a))=ω then ν c else 0) ∧
      (∑ c, if (fun a => c (p a))=ω then ν c else 0) ≤
        (1+4*Real.exp (-20*Real.log r))*(1/(Fintype.card (∀ a, X (p a)):ℝ)) := by
  classical
  have hlog2 : Real.log (2:ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num at hh
    exact hh
  have hehalf : Real.exp (-20*Real.log r) ≤ 1/2 := by
    calc
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hL,hlog2])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2)]; norm_num
  have hkpos : 0 < 2*(2^k) := by positivity
  have hgapexp (s) (φ : Module.Dual (ZMod 2) W) (hφ : φ ≠ 0) :
      |(∑ x : X s, binarySign (φ (raw s x)))/(Fintype.card (X s):ℝ)| ≤ Real.exp (-(lam/4)) :=
    (hgap s φ hφ).trans (by linarith only [Real.add_one_le_exp (-(lam/4))])
  have hmix (exposed : ℕ) (hp : ell ≤ Fintype.card S-exposed) :
      Real.exp (E-(lam/4)*(Fintype.card S-exposed-2*(2^k):ℕ)) ≤
        Real.exp (-20*Real.log r) := by
    apply source_moment_completion_exponent E (lam/4) _ (lam/2) ell 20 (Real.log r)
      (by positivity) (Nat.cast_nonneg _)
    · have hh : ell ≤ 2*(Fintype.card S-exposed-2*(2^k)) := by omega
      have hh' : (ell:ℝ) ≤ 2*(Fintype.card S-exposed-2*(2^k):ℕ) := by exact_mod_cast hh
      linarith only [hh']
    · linarith
    · linarith only [hbudget]
  let p₀ : Fin 0 ↪ S := ⟨Fin.elim0,fun a => Fin.elim0 a⟩
  have hp₀ : ell ≤ Fintype.card S-Fintype.card (Fin 0) := by simpa only [Fintype.card_fin,Nat.sub_zero] using hell
  obtain ⟨hpos,hmass,_⟩ := uniform_sum_reference_injective_marginal X raw target p₀ (2*(2^k)) hkpos
    (by omega) E (lam/4) (Real.exp (-20*Real.log r)) (Real.exp_pos _).le hehalf hmoment hgapexp (hmix (Fintype.card (Fin 0)) hp₀)
  refine ⟨hpos,hmass,?_⟩
  intro P instP p hp ω
  exact (uniform_sum_reference_injective_marginal X raw target p (2*(2^k)) hkpos
    (by omega) E (lam/4) (Real.exp (-20*Real.log r)) (Real.exp_pos _).le hehalf hmoment hgapexp (hmix (Fintype.card P) hp)).2.2 ω
end BinaryAdjacencyRank
