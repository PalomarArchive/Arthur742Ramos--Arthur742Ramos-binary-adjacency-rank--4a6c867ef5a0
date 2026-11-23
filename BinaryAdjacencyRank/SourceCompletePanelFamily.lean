module
public import BinaryAdjacencyRank.BinaryPanelCapacity
public import BinaryAdjacencyRank.BalancedBinaryPanelFamily
public import BinaryAdjacencyRank.PanelFamilyMeanError
public import Mathlib.Analysis.Complex.ExponentialBounds
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The literal source dyadic panels, their balanced controller sets and
all size/capacity bounds are chosen together before any controller defect. -/
theorem exists_source_complete_panel_family (t M : ℕ) (ht : 512 ≤ t) (hM : 4*t ≤ M) :
    ∃ k m : ℕ, ∃ p q : (Fin (2*k) ⊕ Fin m) → ℕ,
    ∃ C : ∀ j, (Fin (p j) ⊕ Fin (q j)) → Finset (Fin t),
    ∃ ℓ : (Fin (2*k) ⊕ Fin m) → Fin t → ℤ,
      (∀ j, 0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8) ∧
      ((∑ j, 2*(p j+q j):ℕ):ℝ) ≤ 32*(M:ℝ)+2*t ∧
      2*k+m ≤ M ∧ ((2*k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 ∧
      t*M ≤ 2*(m*2^(2*k)) ∧
      (∀ j a, (C j (.inl a)).card=q j) ∧ (∀ j a, (C j (.inr a)).card=p j) ∧
      (∀ j i, ℓ j i=∑ a : Fin (p j) ⊕ Fin (q j), if i ∈ C j a then (1:ℤ) else 0) ∧
      (∀ j : Fin (2*k), (∑ i, ℓ (.inl j) i)=2*(2:ℤ)^(j:ℕ)) ∧
      (∀ j : Fin m, (∑ i, ℓ (.inr j) i)=2*(2:ℤ)^(2*k)) ∧
      (∀ j i, |(ℓ j i:ℝ)-(∑ a, (ℓ j a:ℝ))/t| ≤ 1) ∧
      ∀ i, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((2*k+m:ℕ):ℝ) := by
  classical
  obtain ⟨k,hlo,hhi⟩ := exists_source_panel_top_scale t (by omega)
  let m := ⌈(t:ℝ)*M/(2*((2:ℝ)^k)^2)⌉₊
  let p : (Fin (2*k) ⊕ Fin m) → ℕ := Sum.elim (fun j => 2^((j:ℕ)/2)) (fun _ => 2^k)
  let q : (Fin (2*k) ⊕ Fin m) → ℕ := Sum.elim (fun j => 2^((j:ℕ)-(j:ℕ)/2)) (fun _ => 2^k)
  have hbound (j : Fin (2*k) ⊕ Fin m) : p j ≤ 2^k ∧ q j ≤ 2^k := by
    cases j with
    | inl j =>
      constructor <;> dsimp only [p,q,Sum.elim_inl] <;> gcongr <;> omega
    | inr j => exact ⟨le_rfl,le_rfl⟩
  have hside (j : Fin (2*k) ⊕ Fin m) :
      0 < p j ∧ 0 < q j ∧ (p j:ℝ) ≤ (t:ℝ)/8 ∧ (q j:ℝ) ≤ (t:ℝ)/8 := by
    have hp : 0 < p j := by cases j <;> dsimp only [p,Sum.elim_inl,Sum.elim_inr] <;> positivity
    have hq : 0 < q j := by cases j <;> dsimp only [q,Sum.elim_inl,Sum.elim_inr] <;> positivity
    have hp' : (p j:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (hbound j).1
    have hq' : (q j:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast (hbound j).2
    exact ⟨hp,hq,hp'.trans hhi,hq'.trans hhi⟩
  have hpt (j : Fin (2*k) ⊕ Fin m) : p j ≤ t := by
    have hh := (hside j).2.2.1
    have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg _
    exact_mod_cast (show (p j:ℝ) ≤ t by linarith only [hh,ht₀])
  have hqt (j : Fin (2*k) ⊕ Fin m) : q j ≤ t := by
    have hh := (hside j).2.2.2
    have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg _
    exact_mod_cast (show (q j:ℝ) ≤ t by linarith only [hh,ht₀])
  have hprodlo (j : Fin (2*k)) : p (.inl j)*q (.inl j)=2^(j:ℕ) := by
    dsimp only [p,q,Sum.elim_inl]
    rw [← pow_add]
    congr 1
    omega
  have hprodhi (j : Fin m) : p (.inr j)*q (.inr j)=2^(2*k) := by
    dsimp only [p,q,Sum.elim_inr]
    rw [← pow_add]
    congr 1
    omega
  obtain ⟨C,ℓ,hCp,hCq,hℓ,hℓlo,hℓhi,hℓbal⟩ := exists_balanced_binary_panel_family t (2*k) m
    (by omega) p q hpt hqt hprodlo hprodhi
  have hmean : ∀ i : Fin t, |(∑ j, (ℓ j i:ℝ))-(∑ j, 2*(p j:ℝ)*q j)/t| ≤ ((2*k+m:ℕ):ℝ) := by
    have hh := panel_family_controller_mean_error p q C hCp hCq ℓ hℓ
      (by simpa only [Fintype.card_fin] using hℓbal)
    simpa only [Fintype.card_sum,Fintype.card_fin] using hh
  have hk : 2*k+1 ≤ t := by
    have hkpow : (k:ℝ) ≤ (2:ℝ)^k := by
      have hkn : k < 2^k := Nat.lt_two_pow_self
      exact_mod_cast hkn.le
    have ht' : (512:ℝ) ≤ t := by exact_mod_cast ht
    have hh : 2*(k:ℝ)+1 ≤ t := by linarith only [hkpow,hhi,ht']
    exact_mod_cast hh
  have hpairs := source_panel_pair_budget t M k ht (by omega) hlo
  have hksmall : (k:ℝ) ≤ 2*Real.log t := by
    have hpow : (2:ℝ)^k ≤ (t:ℝ) := hhi.trans (by nlinarith only [(Nat.cast_nonneg t: (0:ℝ) ≤ t)])
    have hh := Real.log_le_log (pow_pos (by norm_num : (0:ℝ) < 2) k) hpow
    rw [Real.log_pow] at hh
    have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hmul := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k : (0:ℝ) ≤ k)
    nlinarith only [hh,hmul]
  have hpairsSmall : ((2*k+m:ℕ):ℝ) ≤ 4*Real.log t+128*(M:ℝ)/t+1 := by
    have hm := (source_top_panel_capacity t M k (by omega) hlo).2
    change (m:ℝ) ≤ 128*(M:ℝ)/t+1 at hm
    push_cast
    linarith only [hksmall,hm]
  have hcapacity := (source_top_panel_capacity t M k (by omega) hlo).1
  have hlowcount : (∑ j : Fin (2*k), (2^((j:ℕ)/2)+2^((j:ℕ)-(j:ℕ)/2)))=5*(2^k-1) := by
    exact (Finset.sum_range (n := 2*k) (fun j : ℕ => 2^(j/2)+2^(j-j/2))).symm.trans
      (lower_binary_panel_side_sum k)
  have hcount : (∑ j, 2*(p j+q j))=2*(5*(2^k-1))+4*2^k*m := by
    simp only [Fintype.sum_sum_type,p,q,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.mul_sum,hlowcount,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp only [Nat.cast_id]
    ring
  have hcountR : ((∑ j, 2*(p j+q j):ℕ):ℝ)=2*(5*((2:ℝ)^k-1))+4*(2:ℝ)^k*m := by
    rw [hcount]
    push_cast [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ 2^k)]
    ring
  have hsize := binary_panel_size_bound t k (by omega) (M:ℝ) (Nat.cast_nonneg _) hlo hhi
  refine ⟨k,m,p,q,C,ℓ,hside,?_,hpairs,hpairsSmall,hcapacity,hCp,hCq,hℓ,hℓlo,hℓhi,hℓbal,hmean⟩
  rw [hcountR]
  exact hsize
end BinaryAdjacencyRank
