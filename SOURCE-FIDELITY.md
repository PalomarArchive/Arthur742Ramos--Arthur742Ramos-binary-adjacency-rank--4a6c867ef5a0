# Source fidelity and proof account

Source: *Binary adjacency rank and regular induced subgraphs*, Arthur Freitas
Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz; supplied 18-page manuscript.
SHA-256: `af1d271b1deed45404e6d70970ac6cfb0ca8cbffd56a17528ba9c46a09113e1f`.
This is a source-based formalization, with no claim of mathematical novelty.

## Statement correspondence

| Manuscript | Formal statement and interpretation |
|---|---|
| Theorem 1 | `uniform_binary_rank_bound`: positive absolute b,c and one natural order threshold; actual zero-diagonal adjacency rank; F is exactly max(1,d/log N); the regular-order inequality is strict. |
| Corollary 2(i) | `fixed_binary_rank_bound`: every fixed positive C, its own order threshold, exponent increment b/max(1,C). |
| Corollary 2(ii) | `critical_binary_rank_bound`: the same b,c support the uniform assertion and the displayed critical-range lower bound. |
| Lemma 3 | Finite and uniform trace-cell lemmas prove nonempty physical cells, their masses, affine hulls, Fourier gaps, dyadic moments and prescribed-sum mixing; the canonical trace-moment package discharges all construction budgets. |
| Proposition 4 | `exists_uniform_canonical_packet_replacement`: original physical cells and reserve traces, one frozen set for all later central parity-compatible requests, row weights, both exterior ordinary degree records, original packet label sum, and free-column error below 9 sqrt(ell log r). Its failure bound is 2(exp(-z/4)+2r^-10)+exp(-theta/32); the final simultaneous selection takes the union over all groups. |
| Lemma 5 | The finite physical terminal replacement and candidate zero-event estimates prove the exponential failure bound, including one- and two-candidate moments, conditional rows, exceptional spaces, positive support and weight/table entropy. Actual source parameters are instantiated before Proposition 4. |
| Lemma 6 | Balanced-sign family theorem in every positive even dimension; J ≤ Ct and an absolute positive lower frame bound, obtained from proved concentration and net estimates. |
| Section 4 reserve | Actual finite graphs realize every bounded even-total controller correction, with injective selections, fixed ordinary loads and fixed reserve degrees. Parity completion and physical installation are constructed. |
| Sections 5–6 | `eventually_canonical_source_regular_extraction` and `exists_small_uniform_binary_rank_constants` implement the simultaneous physical replacement, controller correction and strict contradiction; the constants precede graph and rank choices. |
| Proposition 7 | `sparse_error_reduction`: directed off-diagonal error count e, size N²/(2N+4e), rank at most d+1 in the induced graph or its complement. |
| Corollary 8 | `uniform_minimum_binary_rank_bound`: minimum over diagonal completions, absolute positive constants, and a strict uniform regular-order bound. `minimum_binary_rank_consequences` proves both particular assertions with the same constants and strict inequalities. |

The formalization treats graphs on `Fin N`; every finite N-vertex graph admits
such a relabeling. Physical vertices with equal labels remain distinct throughout.
Asymptotic arguments are replaced by explicitly quantified eventual statements
and uniform thresholds. The final theorem has no hypotheses asserting packet
replacement, reserve correction, a Fourier estimate, or the desired conclusion.

## Material proof variations

1. Approximate duality uses endpoint-safe dyadic bins, a maximum-degree pullback,
   and a free binary module indexed by physical column positions. This retains
   repeated labels and proves the required finite losses.
2. The imported inputs are polynomial Freiman–Ruzsa and set BSG. The weighted
   binary concentration and flattening argument is proved locally using spans
   of BSG/PFR subsets, rather than a general nonabelian approximate group.
3. Fourier banks use independent assignment and a weaker concentration exponent
   than equitable sampling. The actual polynomial bank budgets and subsequent
   source thresholds are proved sufficient.
4. Terminal families are obtained by repeated terminal subclass extraction and
   one global remainder threshold. Protected dimension, mass, flatness, records,
   and the relative r^-10 discard estimate are all proved.
5. Fixed-weight sphere estimates use disjoint cross-mask cancellation under a
   tilted Bernoulli law and a proved Stirling denominator bound, rather than a
   Cauchy coefficient integral. The required square-root prefactor and
   exponential mask decay are retained.
6. The transfer reserve explicitly counts two selected vertices per dense or
   sparse capacity unit. This differs from the single sparse term displayed in
   equation (4.1); the same asymptotic capacity budget is proved and used.
7. Proposition 7 uses Mathlib's Turán bound for the independent error-free set,
   rather than the source's random-order averaging proof.

The finite uniform bounds use convenient absolute numerical constants; the
existential constants in the headline statements are unchanged in meaning.
Historical lemmas may use stronger finite hypotheses, but the final construction
proves every such hypothesis before applying them.

## Review status

This mapping is the implementing agent's source comparison. It is not an
independent human review or an endorsement by the manuscript's other authors.
Protected Comparator checks exact formal statement correspondence and the three
kernel checks validate proof terms; neither establishes an editorial verdict.
Bibliographic discussion, motivating examples, and prose explanations are not
separate registry claims.
