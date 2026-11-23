module
public import BinaryAdjacencyRank.Foundations
public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- The degree-correcting requested weight stays in the central third
under the explicit packet and degree error budget, with its original parity. -/
theorem requested_packet_weight_central_parity (m b d degree : ℕ) (B E : ℝ)
    (hb : |(b : ℝ)-(m : ℝ)/2| ≤ B) (he : |(d : ℝ)-degree| ≤ E)
    (hbudget : B+E ≤ (m : ℝ)/6) (hd : Even d) (hdegree : Even degree) :
    degree ≤ b+d ∧
    (m : ℝ)/3 ≤ (b+d-degree : ℕ) ∧ ((b+d-degree : ℕ) : ℝ) ≤ 2*(m : ℝ)/3 ∧
    (b+d-degree)%2 = b%2 := by
  have hb' := abs_le.mp hb
  have he' := abs_le.mp he
  have hlo : (m : ℝ)/3 ≤ (b : ℝ)+d-degree := by linarith only [hb'.1,he'.1,hbudget]
  have hhi : (b : ℝ)+d-degree ≤ 2*(m : ℝ)/3 := by linarith only [hb'.2,he'.2,hbudget]
  have hnonneg : (0 : ℝ) ≤ (b : ℝ)+d-degree := (by positivity : (0 : ℝ) ≤ (m : ℝ)/3).trans hlo
  have hle : degree ≤ b+d := by exact_mod_cast (show (degree : ℝ) ≤ b+d by linarith only [hnonneg])
  have hcast : ((b+d-degree : ℕ) : ℝ) = (b : ℝ)+d-degree := by rw [Nat.cast_sub hle,Nat.cast_add]
  refine ⟨hle,?_,?_,?_⟩
  · rw [hcast]
    exact hlo
  · rw [hcast]
    exact hhi
  · obtain ⟨a,ha⟩ := hd
    obtain ⟨c,hc⟩ := hdegree
    omega

/-- Replacing exactly the own-packet incidence count corrects the degree
when all other incidences are preserved. -/
theorem packet_row_weight_corrects_degree (oldDegree oldWeight target newDegree : ℕ)
    (hfeasible : oldDegree ≤ oldWeight+target)
    (hchange : newDegree+oldWeight = oldDegree+(oldWeight+target-oldDegree)) :
    newDegree = target := by omega
end BinaryAdjacencyRank
