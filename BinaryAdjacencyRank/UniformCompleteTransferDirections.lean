module
public import BinaryAdjacencyRank.IntegerTransferFrame
public import BinaryAdjacencyRank.IntegerTransferReserveSize
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- A fixed finite dense-and-sparse family realizes every zero-sum
integer defect bounded by three times the source correction budget.
Its capacities include both selected vertices per unit and have one
absolute square-root size bound, before any target is specified. -/
theorem exists_uniform_complete_transfer_directions :
    ∃ B : ℝ, 0 < B ∧ ∀ t M : ℕ, Even t → 0 < t →
      (t:ℝ) ≤ M → (t:ℝ)*Real.sqrt (Real.log (4*(t:ℝ)+4)) ≤ M →
      ∃ J : ℕ, ∃ v : (Fin J ⊕ Fin (t-1)) → Fin t → ℤ,
      ∃ cap : (Fin J ⊕ Fin (t-1)) → ℕ,
        (∀ j i, v j i = -1 ∨ v j i = 0 ∨ v j i = 1) ∧
        (∀ j, ∑ i, v j i=0) ∧
        ((2*(∑ j, cap j):ℕ):ℝ) ≤ B*(M:ℝ)*Real.sqrt (t:ℝ) ∧
        ∀ u : Fin t → ℤ, (∑ i, u i)=0 → (∀ i, |(u i:ℝ)| ≤ 3*(M:ℝ)) →
          ∃ a : (Fin J ⊕ Fin (t-1)) → ℤ,
            (∀ j, |a j| ≤ (cap j:ℤ)) ∧ ∀ i, u i=∑ j, a j*v j i := by
  obtain ⟨C,c,hC,hc,hframe⟩ := exists_uniform_integer_transfer_frame
  let A := C/c+2*Real.sqrt C+C+1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨6*A,by positivity,?_⟩
  intro t M ht htpos hM hML
  cases t with
  | zero => omega
  | succ n =>
    classical
    obtain ⟨J,V,hJ,hJC,hV,hVzero,hrepr⟩ := hframe (n+1) ht htpos
    let K := ⌈(3*(M:ℝ))/(c*Real.sqrt (n+1:ℕ))⌉₊
    let H := ⌈Real.sqrt (4*(J:ℝ)*Real.log (4*((n+1:ℕ):ℝ)+4))⌉₊
    let sparse : Fin n → Fin (n+1) → ℤ := fun i =>
      Pi.single i.castSucc (1:ℤ)-Pi.single (Fin.last n) 1
    let v : (Fin J ⊕ Fin n) → Fin (n+1) → ℤ := Sum.elim V sparse
    let cap : (Fin J ⊕ Fin n) → ℕ := Sum.elim (fun _ => K) (fun _ => H)
    have hsparse (i : Fin n) (a : Fin (n+1)) :
        sparse i a = -1 ∨ sparse i a = 0 ∨ sparse i a = 1 := by
      dsimp only [sparse,Pi.sub_apply]
      simp only [Pi.single_apply]
      split_ifs <;> norm_num
    have hzero (j : Fin J ⊕ Fin n) : (∑ i, v j i)=0 := by
      cases j with
      | inl j => exact hVzero j
      | inr j => simp [v,sparse,Finset.sum_sub_distrib]
    have hcapcount : (∑ j : Fin J ⊕ Fin n, cap j)=J*K+n*H := by
      simp only [cap,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_const,
        Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id]
    have hsize := integer_transfer_reserve_size_bound (n+1) J htpos C c (3*(M:ℝ)) hC.le hc
      (by linarith only [hM,(Nat.cast_nonneg M: (0:ℝ)≤M)])
      (by linarith only [hML,(Nat.cast_nonneg M: (0:ℝ)≤M)]) hJC
    refine ⟨J,v,cap,?_,hzero,?_,?_⟩
    · intro j i
      cases j with
      | inl j => rcases hV j i with h|h; exact Or.inr (Or.inr h); exact Or.inl h
      | inr j => exact hsparse j i
    · change ((2*(∑ j : Fin J ⊕ Fin n, cap j):ℕ):ℝ) ≤ 6*A*(M:ℝ)*Real.sqrt (n+1:ℕ)
      rw [hcapcount]
      convert hsize using 1 <;> dsimp only [A,K,H] <;> (try simp only [Nat.add_sub_cancel]) <;> ring
    · intro u huzero hubound
      obtain ⟨_,hrep⟩ := hrepr (3*(M:ℝ)) (by positivity)
      obtain ⟨z,e,hz,hezero,hecap,heq⟩ := hrep u huzero hubound
      let a : (Fin J ⊕ Fin n) → ℤ := Sum.elim z (fun i => e i.castSucc)
      refine ⟨a,?_,?_⟩
      · intro j
        cases j with
        | inl j =>
          change |z j| ≤ (K:ℤ)
          exact_mod_cast (show |(z j:ℝ)| ≤ (K:ℝ) from hz j)
        | inr j =>
          change |e j.castSucc| ≤ (H:ℤ)
          exact_mod_cast (show |(e j.castSucc:ℝ)| ≤ (H:ℝ) from hecap j.castSucc)
      · intro i
        have hs := congrFun (zero_sum_transfer e hezero) i
        simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hs
        rw [heq i,hs]
        simp only [Fintype.sum_sum_type,a,v,Sum.elim_inl,Sum.elim_inr,sparse]
        congr!
end BinaryAdjacencyRank
