module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.DensityIncrement

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-! # Definitions of the multiplicity-preserving Fourier law and recentering
The averages range over physical vertices. Repeated label values are not removed.
-/



/-- The zero Fourier coefficient is one for every nonempty physical set. -/
theorem binaryFourier_zero {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] (f : V → E) (X : Finset V) (hX : X.Nonempty) :
    binaryFourier f X 0 = 1 := by
  have hx : (X.card : ℝ) ≠ 0 := by exact_mod_cast hX.card_ne_zero
  simp [binaryFourier, hx]


end BinaryAdjacencyRank
