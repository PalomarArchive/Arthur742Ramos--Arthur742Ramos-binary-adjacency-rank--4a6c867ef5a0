module

public import BinaryAdjacencyRank.BinarySpectrum

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-- Raising the Fourier threshold can only shrink the physical spectrum. -/
theorem binarySpectrum_antitone_threshold {V E : Type*} [AddCommGroup E]
    [Module (ZMod 2) E] [FiniteDimensional (ZMod 2) E]
    (f : V → E) (X : Finset V) (η η' : ℝ) (hη : η ≤ η') :
    binarySpectrum f X η' ⊆ binarySpectrum f X η := by
  intro L hL
  exact (mem_binarySpectrum f X η L).mpr (hη.trans ((mem_binarySpectrum f X η' L).mp hL))

end BinaryAdjacencyRank
