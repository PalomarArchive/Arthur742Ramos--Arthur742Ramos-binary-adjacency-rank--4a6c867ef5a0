module

public import BinaryAdjacencyRank.RowCharacterQuotient
public import BinaryAdjacencyRank.ConditionalFourier

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A feasible physical tuple supplies affine coordinates for all tuples
with the same total label, in the actual sum-zero row variation space. -/
theorem exists_conditioned_row_coordinates {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] {A : I → Type*} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → E) (v : E) (x₀ : ∀ i, A i) (hx₀ : (∑ i, f i (x₀ i)) = v) :
    ∃ u : (∀ i, A i) → sumZeroRowSpace (I := I) (E := E),
      ∀ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
        ∀ i, (u x).val i = f i (x i) - f i (x₀ i) := by
  let F := Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)
  have hmem (x : ∀ i, A i) (hx : x ∈ F) :
      (fun i => f i (x i) - f i (x₀ i)) ∈ sumZeroRowSpace := by
    apply (mem_sumZeroRowSpace _).mpr
    rw [Finset.sum_sub_distrib, (Finset.mem_filter.mp hx).2, hx₀, sub_self]
  let u := fun x => if hx : x ∈ F then ⟨(fun i => f i (x i) - f i (x₀ i)), hmem x hx⟩ else
    (0 : sumZeroRowSpace (I := I) (E := E))
  refine ⟨u, ?_⟩
  intro x hx i
  have hxF : x ∈ F := hx
  simp only [u, dif_pos hxF]

/-- Recentring at a feasible physical tuple introduces only the reference
phase in the conditional row-test Fourier coefficient. -/
theorem conditioned_row_character_phase {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] {A : I → Type*} [∀ i, Fintype (A i)]
    (f : ∀ i, A i → E) (v : E) (x₀ : ∀ i, A i)
    (u : (∀ i, A i) → sumZeroRowSpace (I := I) (E := E))
    (hu : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
      ∀ i, (u x).val i = f i (x i) - f i (x₀ i)) (T : I → Module.Dual (ZMod 2) E) :
    binaryFourier u (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)) (rowTestMap T) =
      (∏ i, binarySign (T i (f i (x₀ i)))) *
        ((∑ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
          ∏ i, binarySign (T i (f i (x i)))) /
          (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card) := by
  let F := Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)
  have hterm (x : ∀ i, A i) (hx : x ∈ F) :
      binarySign ((rowTestMap T) (u x)) = (∏ i, binarySign (T i (f i (x₀ i)))) *
        ∏ i, binarySign (T i (f i (x i))) := by
    rw [rowTestMap_apply]
    simp only [hu x hx, ZModModule.sub_eq_add, map_add, binarySign_sum, binarySign_add,
      Finset.prod_mul_distrib]
    ring
  change (∑ x ∈ F, binarySign ((rowTestMap T) (u x))) / F.card = _
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  ring

/-- The actual conditional row-character magnitude is the shifted-product
Fourier numerator divided by the exact sum probability. -/
theorem conditioned_row_character_quotient_abs {I E : Type*} [Fintype I] [DecidableEq I]
    [AddCommGroup E] [Module (ZMod 2) E] [Fintype E] [FiniteDimensional (ZMod 2) E]
    [Fintype (Module.Dual (ZMod 2) E)] {A : I → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (f : ∀ i, A i → E) (v : E) (x₀ : ∀ i, A i)
    (hfeasible : (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).Nonempty)
    (u : (∀ i, A i) → sumZeroRowSpace (I := I) (E := E))
    (hu : ∀ x ∈ Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v),
      ∀ i, (u x).val i = f i (x i) - f i (x₀ i)) (T : I → Module.Dual (ZMod 2) E) :
    |binaryFourier u (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)) (rowTestMap T)| =
      |(∑ L : Module.Dual (ZMod 2) E, binarySign (L v) *
        ∏ i, ((∑ x : A i, binarySign ((L + T i) (f i x))) / Fintype.card (A i))) /
        ((Fintype.card E : ℝ) *
          (Finset.univ.filter (fun x : (∀ i, A i) => ∑ i, f i (x i) = v)).card /
            Fintype.card (∀ i, A i))| := by
  rw [conditioned_row_character_phase f v x₀ u hu T, abs_mul, Finset.abs_prod]
  simp only [binarySign_abs, Finset.prod_const_one, one_mul]
  rw [conditional_sum_fourier_quotient f T v hfeasible]

end BinaryAdjacencyRank
