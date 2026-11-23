module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The four actual packet records have the finite source cardinality. -/
theorem packet_record_type_card (H m : ℕ) {E : Type*} [Fintype E]
    [AddCommGroup E] [Module (ZMod 2) E] :
    Fintype.card ((Fin H → Fin (m + 1)) × (Fin m → Fin (H + 1)) × E × (Fin m → ZMod 2)) =
      (m + 1) ^ H * (H + 1) ^ m * 2 ^ (Module.finrank (ZMod 2) E + m) := by
  rw [pow_add]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := E), ZMod.card]
  ring

/-- Recording exterior row loads, individual exterior column degrees,
the original label sum and column parity fixes exactly these physical
quantities without exposing the ordinary group labels. -/
theorem exists_packet_record_map (H m : ℕ) {Ω E : Type*}
    [AddCommGroup E] (adj : Fin H → Ω → Prop) (f : Ω → E)
    (parity : (Fin m → Ω) → Fin m → ZMod 2) :
    ∃ rec : (Fin m → Ω) →
      ((Fin H → Fin (m + 1)) × (Fin m → Fin (H + 1)) × E × (Fin m → ZMod 2)),
      ∀ y y', rec y = rec y' →
        (∀ i : Fin H, ((Finset.univ.filter fun j : Fin m => adj i (y j)).card) =
          (Finset.univ.filter fun j : Fin m => adj i (y' j)).card) ∧
        (∀ j : Fin m, ((Finset.univ.filter fun i : Fin H => adj i (y j)).card) =
          (Finset.univ.filter fun i : Fin H => adj i (y' j)).card) ∧
        (∑ j, f (y j)) = (∑ j, f (y' j)) ∧ parity y = parity y' := by
  classical
  let rows (y : Fin m → Ω) (i : Fin H) : Fin (m + 1) :=
    ⟨(Finset.univ.filter fun j : Fin m => adj i (y j)).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.filter_subset (fun j : Fin m => adj i (y j)) Finset.univ))⟩
  let cols (y : Fin m → Ω) (j : Fin m) : Fin (H + 1) :=
    ⟨(Finset.univ.filter fun i : Fin H => adj i (y j)).card,
      Nat.lt_succ_of_le (by simpa using Finset.card_le_card (Finset.filter_subset (fun i : Fin H => adj i (y j)) Finset.univ))⟩
  refine ⟨fun y => (rows y, cols y, (∑ j, f (y j)), parity y), ?_⟩
  intro y y' h
  have hr := congrArg Prod.fst h
  have hc := congrArg (fun t => t.2.1) h
  have hf := congrArg (fun t => t.2.2.1) h
  have hp := congrArg (fun t => t.2.2.2) h
  refine ⟨?_, ?_, hf, hp⟩
  · intro i
    exact congrArg Fin.val (congrFun hr i)
  · intro j
    exact congrArg Fin.val (congrFun hc j)

/-- The original packet-sum record fixes every affine combination
obtained by applying a common linear map to the original labels. -/
theorem packet_sum_record_fixes_linear_image {I Ω V E : Type*} [Fintype I]
    [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup E] [Module (ZMod 2) E]
    (f : Ω → V) (A : V →ₗ[ZMod 2] E) (y y' : I → Ω)
    (h : (∑ i, f (y i)) = ∑ i, f (y' i)) :
    (∑ i, A (f (y i))) = ∑ i, A (f (y' i)) := by
  rw [← map_sum, ← map_sum, h]
end BinaryAdjacencyRank

namespace BinaryAdjacencyRank

/-- A column's parity is known from the common row-label sum and its
affine form, before the individual ordinary labels are exposed. -/
theorem affine_column_parity_from_sum {I V : Type*} [Fintype I]
    [AddCommGroup V] [Module (ZMod 2) V]
    (L : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) (x : I → V) (W : V)
    (hW : (∑ i, x i) = W) :
    (∑ i, (L (x i) + c)) = L W + (Fintype.card I : ZMod 2) * c := by
  rw [Finset.sum_add_distrib, ← map_sum, hW]
  simp

/-- The exact finite packet-record count has the required exp(O(r log r))
size whenever the source role bounds hold. -/
theorem packet_record_exponential_bound (H m d r : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hH : H ≤ 2 * r) (hm : m ≤ r)
    (hd : (d : ℝ) ≤ C * r * Real.log ((r : ℝ) + 2)) :
    (((m + 1) ^ H * (H + 1) ^ m * 2 ^ (d + m) : ℕ) : ℝ) ≤
      Real.exp ((C + 5) * r * Real.log ((r : ℝ) + 2)) := by
  let L := Real.log ((r : ℝ) + 2)
  have hr₀ : (0 : ℝ) ≤ r := by positivity
  have hm₀ : (0 : ℝ) ≤ m := by positivity
  have hH₀ : (0 : ℝ) ≤ H := by positivity
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [hr₀])
  have hlog2₀ : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog2₁ : Real.log 2 ≤ (1 : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [hh]
  have hlog2L : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by linarith only [hr₀])
  have hmR : (m : ℝ) ≤ r := by exact_mod_cast hm
  have hHR : (H : ℝ) ≤ 2 * r := by exact_mod_cast hH
  have hlogm : Real.log ((m : ℝ) + 1) ≤ L := Real.log_le_log (by positivity) (by linarith only [hmR])
  have hlogH : Real.log ((H : ℝ) + 1) ≤ Real.log 2 + L := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : (r : ℝ) + 2 ≠ 0)]
    apply Real.log_le_log (by positivity)
    linarith only [hHR]
  have h₁ : (H : ℝ) * Real.log ((m : ℝ) + 1) ≤ 2 * r * L :=
    mul_le_mul hHR hlogm (Real.log_nonneg (by linarith only [hm₀])) (by positivity)
  have h₂ : (m : ℝ) * Real.log ((H : ℝ) + 1) ≤ 2 * r * L := by
    have h₁ := mul_le_mul hmR hlogH (Real.log_nonneg (by linarith only [hH₀])) (by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hlog2L (by positivity : (0 : ℝ) ≤ r)
    nlinarith only [h₁, h₂]
  have h₃ : ((d : ℝ) + m) * Real.log 2 ≤ C * r * L + r * L := by
    have h₁ := mul_le_mul_of_nonneg_left hlog2₁ (by positivity : (0 : ℝ) ≤ d)
    have h₂ := mul_le_mul hmR hlog2L hlog2₀ (by positivity : (0 : ℝ) ≤ r)
    change (d : ℝ) ≤ C * r * L at hd
    nlinarith only [h₁, h₂, hd]
  have hexp : (H : ℝ) * Real.log ((m : ℝ) + 1) +
      (m : ℝ) * Real.log ((H : ℝ) + 1) + ((d : ℝ) + m) * Real.log 2 ≤ (C + 5) * r * L := by
    nlinarith only [h₁, h₂, h₃]
  push_cast
  rw [show ((m : ℝ) + 1) ^ H = Real.exp ((H : ℝ) * Real.log ((m : ℝ) + 1)) by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)],
    show ((H : ℝ) + 1) ^ m = Real.exp ((m : ℝ) * Real.log ((H : ℝ) + 1)) by
      rw [Real.exp_nat_mul, Real.exp_log (by positivity)],
    show (2 : ℝ) ^ (d + m) = Real.exp (((d : ℝ) + m) * Real.log 2) by
      rw [← Nat.cast_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]]
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.mpr hexp
end BinaryAdjacencyRank
