# Completed proof dependency map

The mathematical dependencies for the five original headline targets are
implemented. `SOURCE-FIDELITY.md` records their literal correspondence and
material proof variations. This file replaces the earlier work-in-progress gap
list; historical milestone reports remain in `evidence/`.

| Stage | Principal proof modules |
|---|---|
| Graph invariants and alternating representation | `Definitions`, `StatementDefinitions`, `Foundations`, `BinaryRepresentation`, `GraphRestrictions` |
| Affine restriction and small spectrum | `DensityIncrement`, `ApproximateDualityGlobal`, `IndexedApproximateDuality`, `SpectrumBound`, `UniformGraphSpectrum` |
| PFR/BSG and weighted flattening | `PFRBridge`, `BSGBridge`, `CountingEnergyBSG`, `WeightedSubspaceConcentration`, `ConvolutionFlattening` |
| Trace cells, moments and physical mixing | `TraceCellStructure`, `PhysicalConvolutionMoments`, `FiniteTraceCellLemma`, `UniformTraceCellLemma`, `UniformCanonicalTraceMoments` |
| Banks and protected reserve installation | `UniformFourierBanks`, `UniformGraphReserve`, `UniformCanonicalReserveData`, `UniformSourceConstruction` |
| Balanced family and complete reserve | `BalancedSignFamily`, `CompleteSourceReservePattern`, `FullReserveParityCompletion` |
| Exact canonical reference law | `CanonicalReferenceLaw`, `UniformCanonicalReferenceLaw`, `CanonicalReferenceRoleSplit`, `CanonicalReferenceRawSum`, `CanonicalReferenceParity` |
| Candidate families and row replacement | `CanonicalSupportedTerminalFamily`, `CanonicalExteriorDiscard`, `CanonicalTerminalProtectedStructure`, `CanonicalTerminalPacketReplacement` |
| Actual packet replacement | `CanonicalPacketReplacement` |
| Reference degree tails and group defects | `CanonicalFiniteSetDegreeTails`, `UniformCanonicalOrdinaryDegreeTails`, `CanonicalGroupDefectConcentration`, `CanonicalReferenceGoodSelection` |
| Simultaneous corrections and physical extraction | `ReplacementPacketColumnBound`, `PhysicalPacketDegreeAssembly`, `PhysicalControllerDegreeBounds`, `CanonicalRegularExtraction`, `CanonicalSourceAssembly` |
| Uniform theorem and corollaries | `MainTheorems`, `Corollaries`, `MinimumRankUniformTransfer`, `MinimumRankConsequences` |
| Sparse errors | `SparseErrors` |

The full axiom audit enumerates every local theorem, including helpers not
selected for the supplementary comparison. Challenge declarations are independent
Mathlib-only statements. The aggregate comparison replays selected intermediate
statements and their actual proof dependencies; the headline configuration
selects the five manuscript conclusions directly.

`formalization.yaml` records human responsibility, automated contributions,
source provenance and the absence of independent human review. Publication and
registry registration are separate from preparing and checking this package.
