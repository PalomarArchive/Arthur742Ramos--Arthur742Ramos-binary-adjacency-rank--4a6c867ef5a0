module

public import BinaryAdjacencyRank.StatementDefinitions

public import BinaryAdjacencyRank.Definitions
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Quotient.Bilinear

public section
open scoped Classical BigOperators
namespace BinaryAdjacencyRank

/-! # Auditable definitions of the canonical binary representation
The sole helper proof here establishes symmetry to construct the quotient form.
Alternation, nondegeneracy, exact rank and graph representation are proved in
BinaryRepresentation.lean and checked against AlgebraChallenge.lean.
-/







end BinaryAdjacencyRank
