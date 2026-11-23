module
public import BinaryAdjacencyRank.SphereCosetNonempty
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A finite physical bank and its intrinsic labels extend to a common
ambient sample type without changing normalization, support, or any Fourier
coefficient. This permits independent rows with different banks. -/
theorem exists_uniform_bank_label_extension {Ω E : Type*} [Fintype Ω] [DecidableEq Ω]
    [AddCommGroup E] [Module (ZMod 2) E]
    (A : Finset Ω) (hA : A.Nonempty) (f : A → E) :
    let μ := fun x : Ω => if x ∈ A then 1/(A.card : ℝ) else 0
    ∃ F : Ω → E, (∀ x (hx : x ∈ A), F x = f ⟨x,hx⟩) ∧
      (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x) = 1 ∧
      (∀ x, 0 < μ x → x ∈ A) ∧
      ∀ L : Module.Dual (ZMod 2) E,
        (∑ x : Ω, μ x*binarySign (L (F x))) =
          (∑ x : A, binarySign (L (f x)))/(Fintype.card A : ℝ) := by
  classical
  let μ := fun x : Ω => if x ∈ A then 1/(A.card : ℝ) else 0
  let F : Ω → E := fun x => if hx : x ∈ A then f ⟨x,hx⟩ else 0
  have hF (x : Ω) (hx : x ∈ A) : F x = f ⟨x,hx⟩ := by
    dsimp only [F]
    rw [dif_pos hx]
  refine ⟨F,hF,?_,uniform_bank_mass A hA,?_,?_⟩
  · intro x
    dsimp only [μ]
    split_ifs <;> positivity
  · intro x hx
    by_contra h
    change 0 < (if x ∈ A then 1/(A.card : ℝ) else 0) at hx
    rw [if_neg h] at hx
    exact lt_irrefl 0 hx
  · intro L
    rw [uniform_bank_weighted_average,Fintype.card_coe]
    congr 1
    rw [← Finset.sum_coe_sort A (fun x => binarySign (L (F x)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [hF x.val x.property]
end BinaryAdjacencyRank
