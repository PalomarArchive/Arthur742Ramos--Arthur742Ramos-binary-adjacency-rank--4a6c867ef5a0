# Binary adjacency rank and regular induced subgraphs

Lean formalization of the supplied manuscript by Arthur Freitas Ramos, David
Barros Hulak, and Ruy J. G. B. de Queiroz. Theorem 1, both parts of Corollary 2,
Proposition 7, and Corollary 8 (including its particular consequences) have unconditional proofs.
The packet replacement, trace mixing, balanced sign family, and completed
reserve constructions are proved and instantiated in the final graph argument.

For an N-vertex graph, let z = log N and F = max(1, rank₂(A(G))/z). The principal
result gives absolute b,c > 0 and a threshold independent of G such that
F ≤ c(log z)^(1/3) implies reg(G) > z^(1+b/F). Here A(G) has zero diagonal,
rank₂ is matrix rank over ZMod 2, and reg(G) is the largest order of an induced
regular subgraph. The minimum-rank result minimizes over all binary diagonal
completions. Sparse off-diagonal errors are counted as directed matrix entries.

## Entry points

- `Challenge.lean` states the five headline targets using only Mathlib imports
  and concrete definitions. Its placeholders are statement declarations.
- `Solution.lean` imports the proofs; it never imports a Challenge module.
- `BinaryAdjacencyRank/MainTheorems.lean` proves the four asymptotic headlines.
- `BinaryAdjacencyRank/SparseErrors.lean` proves Proposition 7.
- `BinaryAdjacencyRank/CanonicalPacketReplacement.lean` proves the actual physical
  packet assertion with an explicit uniform failure bound.
- `BinaryAdjacencyRank/CanonicalSourceAssembly.lean` simultaneously replaces the
  packets, corrects the controller defects, and extracts the regular graph.
- `CompanionChallenge.lean` independently states selected intermediate results.
- `PROOF-OBLIGATIONS.md` maps the manuscript to its proved dependencies.
- `SOURCE-FIDELITY.md` records proof variations and the scope of the comparison.

## Reproduction

Install the pinned Lean toolchain, then run from this directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 scripts/check-lean-sources.py
scripts/verify-comparator.sh
scripts/verify-comparator.sh comparator-companions.json
```

`comparator.json` selects the five headline declarations. The verification
script uses the toolchain's protected Comparator with con-ron, NanoDa, and Lean's
kernel, permitting only `propext`, `Classical.choice`, and `Quot.sound`. The
companion configuration provides a larger supplementary comparison. Proof
sources contain no unproved declarations or extra logical assumptions.

The exact Lean, Mathlib, PFR, and AddCombi revisions are pinned in
`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json`. PFR supplies polynomial
Freiman–Ruzsa and AddCombi supplies set BSG; the manuscript-specific quantitative
bridges, weighted argument, probability estimates, and graph constructions are
proved locally.

## Provenance and review

Arthur Ramos is the named author and responsible maintainer, as confirmed by
the requesting user. The Lean development was generated with OpenAI Codex;
this is disclosed in `formalization.yaml`. No independent human proof review,
author endorsement, or Palomar editorial decision is claimed. Kernel acceptance
checks the formal propositions; the source comparison is a separate documented
self-assessment.

The supplied 18-page PDF has SHA-256
`af1d271b1deed45404e6d70970ac6cfb0ca8cbffd56a17528ba9c46a09113e1f`.
The PDF is not redistributed because its license was not supplied. This
repository is Apache-2.0; upstream dependencies retain their licenses and credit.

The checked Verso preview is `evidence/rendered-challenge/Challenge/index.html`;
serve `evidence/rendered-challenge/` over HTTP for its interactive browser view.

Current verification reports are in `evidence/`. Earlier reports with milestone
names describe historical snapshots. This package prepares a local submission;
registry registration and publication are separate actions.
