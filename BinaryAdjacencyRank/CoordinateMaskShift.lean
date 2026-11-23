module
public import BinaryAdjacencyRank.BinaryMaskGeometry
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- A coordinate mask has exactly one nonzero bit. -/
theorem coordinate_mask_weight {I : Type*} [Fintype I] [DecidableEq I] (j : I) :
    (Finset.univ.filter (fun i => (Pi.single (M := fun _ : I => ZMod 2) j (1 : ZMod 2)) i = 1)).card = 1 := by
  have hs : (Finset.univ.filter (fun i => (Pi.single (M := fun _ : I => ZMod 2) j (1 : ZMod 2)) i = 1)) = {j} := by
    ext i
    by_cases h : i = j <;> simp [Pi.single_apply,h]
  rw [hs,Finset.card_singleton]

/-- Flipping one coordinate decreases weight and complementary weight by
at most one. -/
theorem coordinate_shift_min_weight {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → ZMod 2) (j : I) (D : ℕ)
    (hD : D ≤ min (Finset.univ.filter (fun i => w i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => w i = 1)).card)) :
    D-1 ≤ min (Finset.univ.filter (fun i => (w+Pi.single (M := fun _ : I => ZMod 2) j 1) i = 1)).card
      (Fintype.card I - (Finset.univ.filter (fun i => (w+Pi.single (M := fun _ : I => ZMod 2) j 1) i = 1)).card) := by
  let d : I → ZMod 2 := Pi.single (M := fun _ : I => ZMod 2) j 1
  let one : I → ZMod 2 := fun _ => 1
  have hd : (Finset.univ.filter (fun i => d i = 1)).card = 1 := coordinate_mask_weight j
  have hsum : (w+d)+d = w := by rw [add_assoc,ZModModule.add_self,add_zero]
  have h₁ := binary_mask_add_weight_le (w+d) d
  rw [hsum,hd] at h₁
  have h₂ := binary_mask_add_weight_le (w+d+one) d
  have hsum' : (w+d+one)+d = w+one := by
    calc
      _ = (w+one)+(d+d) := by abel
      _ = _ := by rw [ZModModule.add_self,add_zero]
  rw [hsum',hd] at h₂
  have hc (a : I → ZMod 2) : (Finset.univ.filter (fun i => (a+one) i = 1)).card =
      Fintype.card I - (Finset.univ.filter (fun i => a i = 1)).card := binary_mask_complement_weight a
  rw [hc w,hc (w+d)] at h₂
  dsimp only [d] at h₁ h₂
  omega

/-- The literal coefficient dot product of a coordinate mask is its bit. -/
theorem coefficient_coordinate_eval {I : Type*} [Fintype I] [DecidableEq I]
    (e : (I → ZMod 2) ≃ₗ[ZMod 2] Module.Dual (ZMod 2) (I → ZMod 2))
    (he : ∀ v x, e v x = ∑ i, v i * x i) (j : I) (x : I → ZMod 2) :
    e (Pi.single (M := fun _ : I => ZMod 2) j 1) x = x j := by
  rw [he]
  simp [Pi.single_apply]
end BinaryAdjacencyRank
