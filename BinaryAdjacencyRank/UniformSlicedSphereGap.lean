module
public import BinaryAdjacencyRank.SlicedSphereSpectralGap
public import BinaryAdjacencyRank.UniformBankConditioning
public import BinaryAdjacencyRank.WeightSphereGap
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank
/-- The finite physical slice is nonempty and its literal uniform word law
has a uniform gap for every mask outside the registered code. -/
theorem central_uniform_sliced_sphere_gap {I : Type*} [Fintype I] [DecidableEq I]
    (K : Submodule (ZMod 2) (I → ZMod 2)) (hones : (fun _ : I => (1 : ZMod 2)) ∈ K)
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (D R k : ℕ)
    (hn : 2 ≤ Fintype.card I) (hlo : (Fintype.card I : ℝ) / 4 ≤ k)
    (hhi : (k : ℝ) ≤ 3 * Fintype.card I / 4)
    (hdistance : ∀ v ∈ K, v ≠ 0 → v ≠ (fun _ => 1) →
      D ≤ min (Finset.univ.filter (fun i => v i = 1)).card
        (Fintype.card I - (Finset.univ.filter (fun i => v i = 1)).card))
    (hRD : 2*R < D) (hRn : 2*R < Fintype.card I)
    (hbudget : (2 : ℝ) ^ Module.finrank (ZMod 2) K *
      ((Real.exp 1 ^ 2 / Real.sqrt (2 * Real.pi)) * Real.sqrt (Fintype.card I) *
        Real.exp (-Real.log (8 / 5 : ℝ) * R)) ≤ 1/8)
    (u : I → ZMod 2) (hu : (∑ i, u i) = (k : ZMod 2))
    (v : I → ZMod 2) (hvK : v ∉ K) :
    let A := (Finset.univ.filter (fun x : I → ZMod 2 =>
      (Finset.univ.filter (fun i => x i = 1)).card = k)).filter
        (fun x => x-u ∈ (K.map e.toLinearMap).dualCoannihilator)
    A.Nonempty ∧ |(∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ)| ≤ 13/16 := by
  classical
  let B := Finset.univ.filter (fun x : I → ZMod 2 =>
    (Finset.univ.filter (fun i => x i = 1)).card = k)
  let C := K.map e.toLinearMap
  let A := B.filter (fun x => x-u ∈ C.dualCoannihilator)
  let μ := fun x : I → ZMod 2 => if x ∈ B then 1 / (B.card : ℝ) else 0
  obtain ⟨hpos,hgap⟩ := central_sliced_sphere_spectral_gap K hones e he D R k hn hlo hhi
    hdistance hRD hRn hbudget u hu v hvK
  change (0 < ∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0) at hpos
  change A.Nonempty ∧ _
  have hA : A.Nonempty := by
    by_contra h
    have hz : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hh := uniform_bank_event_mass B (fun x => x-u ∈ C.dualCoannihilator)
    change (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0) =
      (A.card : ℝ) / B.card at hh
    rw [hz,Finset.card_empty,Nat.cast_zero,zero_div] at hh
    rw [hh] at hpos
    exact lt_irrefl 0 hpos
  have hid := uniform_bank_conditioned_event_average B (fun x => x-u ∈ C.dualCoannihilator)
    (fun x => binarySign (e v x))
  change ((∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x * binarySign (e v x) else 0) /
    (∑ x : I → ZMod 2, if x-u ∈ C.dualCoannihilator then μ x else 0)) =
      (∑ x ∈ A, binarySign (e v x)) / (A.card : ℝ) at hid
  rw [hid] at hgap
  exact ⟨hA,hgap⟩
end BinaryAdjacencyRank
