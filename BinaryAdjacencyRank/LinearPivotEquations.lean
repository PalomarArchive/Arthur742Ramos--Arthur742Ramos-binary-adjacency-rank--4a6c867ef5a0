module
public import BinaryAdjacencyRank.IndependentPivotBound
public import BinaryAdjacencyRank.FiniteProductConditioning
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false

/-- A coefficient left inverse acts as a left inverse on vectors in
any binary module, including the entire space of packet linear forms. -/
theorem scalar_matrix_left_inverse {P Q E : Type*} [Fintype P] [Fintype Q]
    [DecidableEq Q] [AddCommGroup E] [Module (ZMod 2) E]
    (M : P → Q → ZMod 2) (N : Q → P → ZMod 2)
    (hNM : ∀ i j, (∑ k, N i k * M k j) = if i = j then 1 else 0)
    (a : Q → E) (i : Q) :
    (∑ k, N i k • (∑ j, M k j • a j)) = a i := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hNM]
  simp

/-- Invertible pivot coefficients determine all pivot form values uniquely. -/
theorem scalar_matrix_pivot_injective {P Q E : Type*} [Fintype P] [Fintype Q]
    [DecidableEq Q] [AddCommGroup E] [Module (ZMod 2) E]
    (M : P → Q → ZMod 2) (N : Q → P → ZMod 2)
    (hNM : ∀ i j, (∑ k, N i k * M k j) = if i = j then 1 else 0) :
    Function.Injective (fun a : Q → E => fun k : P => ∑ j, M k j • a j) := by
  intro a b hab
  funext i
  rw [← scalar_matrix_left_inverse M N hNM a i, ← scalar_matrix_left_inverse M N hNM b i]
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (fun e => N i k • e) (congrFun hab k)

/-- Joint independent affine pivot equations have at most the product of
the physical pivot-atom masses, with all nonpivot positions integrated out. -/
theorem independent_linear_pivot_equations_bound {P Q Ω E : Type*}
    [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype Ω]
    [AddCommGroup E] [Module (ZMod 2) E] [DecidableEq E]
    (μ : P → Ω → ℝ) (ν : Q → Ω → ℝ)
    (hμ : ∀ i x, 0 ≤ μ i x) (hν : ∀ j x, 0 ≤ ν j x)
    (hmass : ∀ j, (∑ x, ν j x) = 1)
    (f : P → Ω → E) (p : P → ℝ)
    (hbound : ∀ i a, (∑ x : Ω, if f i x = a then μ i x else 0) ≤ p i)
    (M N : P → P → ZMod 2)
    (hNM : ∀ i j, (∑ k, N i k * M k j) = if i = j then 1 else 0)
    (target : (Q → Ω) → P → E) :
    (∑ ω : (P ⊕ Q) → Ω,
      if (∀ k, (∑ j, M k j • f j (ω (Sum.inl j))) = target (fun j => ω (Sum.inr j)) k)
      then ∏ i : P ⊕ Q, Sum.elim μ ν i (ω i) else 0) ≤ ∏ i, p i := by
  classical
  rw [finite_product_split_event]
  have hu : ∀ (η : Q → Ω) (a b : P → E),
      (∀ k, (∑ j, M k j • a j) = target η k) →
      (∀ k, (∑ j, M k j • b j) = target η k) → a = b := by
    intro η a b ha hb
    apply scalar_matrix_pivot_injective M N hNM
    funext k
    exact (ha k).trans (hb k).symm
  have hb := independent_pivot_constraint_bound μ ν hμ hν hmass f p hbound
    (fun a η => ∀ k, (∑ j, M k j • a j) = target η k) hu
  convert hb using 1
  apply Finset.sum_congr rfl
  intro η _
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  simp only [Sum.elim_inl, Sum.elim_inr]
end BinaryAdjacencyRank
