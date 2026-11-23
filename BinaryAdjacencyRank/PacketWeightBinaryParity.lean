module
public import BinaryAdjacencyRank.PacketWeightCorrection
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The requested degree-correcting weight has exactly the reference
binary row trace, as required by the all-ones registered code equation. -/
theorem requested_packet_weight_binary_parity (b d degree : ℕ)
    (hfeasible : degree ≤ b+d) (hd : Even d) (hdegree : Even degree) :
    ((b+d-degree : ℕ) : ZMod 2) = (b : ZMod 2) := by
  have hd₀ : (d : ZMod 2) = 0 := by
    obtain ⟨a,ha⟩ := hd
    rw [ha,Nat.cast_add]
    exact CharTwo.add_self_eq_zero _
  have hdegree₀ : (degree : ZMod 2) = 0 := by
    obtain ⟨a,ha⟩ := hdegree
    rw [ha,Nat.cast_add]
    exact CharTwo.add_self_eq_zero _
  rw [Nat.cast_sub hfeasible,Nat.cast_add,hd₀,hdegree₀,add_zero,sub_zero]
end BinaryAdjacencyRank
