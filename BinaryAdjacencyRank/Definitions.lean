module

public import BinaryAdjacencyRank.StatementDefinitions

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

attribute [local instance] Classical.propDecidable

/-! # Literal finite graph invariants
Natural logarithms and real powers are used throughout, as in the manuscript.
The empty vertex set is permitted; its regularity does not affect a positive maximum.
-/
namespace BinaryAdjacencyRank

end BinaryAdjacencyRank
