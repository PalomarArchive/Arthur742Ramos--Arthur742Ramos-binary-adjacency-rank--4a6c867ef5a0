# Verification account

The final local snapshot proves all five original headline targets and the
particular minimum-rank consequences. The selected supplementary statements
include actual packet replacement and final source graph assembly.

- `build-complete.log`: all 50 Challenge modules, root and Solution, 4559 jobs.
- `comparator-complete-headlines.log`: protected toolchain Comparator, all five
  exact Challenge targets; con-ron, NanoDa and Lean accepted.
- `comparator-complete-companions.log`: protected comparison of 638 selected
  targets and their proof dependencies; the same three kernels accepted.
- `axioms-complete.log`: every one of the 1086 local theorem declarations plus
  the upstream PFR and BSG inputs; only `propext`, `Classical.choice`, `Quot.sound`.
- `complete-*-deps.json`: compiler import reports for every Challenge module;
  their imports are Init/Mathlib only.
- `canonical-intake-complete.json`: current Palomar source and metadata intake
  functions, from PalomarSubmission commit 14aa8d6b3c2f14a8540605e37144560b9a00e7e7.
- `metadata-schema-complete.json`: upstream v0.4 JSON schema validation.
- `license-complete.json`: the canonical Licensee 10.0.0 detector reports
  Apache-2.0 for the root license.
- `core-notation-audit-complete.json`: canonical core-only printing and audit of
  all five headline declaration types, without candidate printing extensions.
- `rendered-challenge/`: Verso output sanitized with the current canonical
  Palomar renderer. Its own artifact manifest binds the rendered files.
- `render-visual-inspection-complete.json` and `rendered-*.png`: Chromium
  inspection of every compared headline, with no page errors. Desktop text was
  visually inspected, and the mobile document has no page-width overflow;
  preformatted source remains horizontally scrollable.

The render used the pinned Verso v4.35.0-rc2 release and the same Challenge bytes,
with a separate local rendering workspace reusing pinned dependency checkouts.
It was not an official registry rendering workflow. The metadata/source intake
checks were run locally, and no remote editorial review or registration occurred.

The author and responsible-maintainer name Arthur Ramos was confirmed by the
requesting user. The work was generated with OpenAI Codex, and the source-fidelity
comparison is a documented self-assessment. No independent human review is
claimed. Earlier milestone reports describe historical snapshots.

`status-complete.json` binds current sources, configuration and evidence hashes.
Run `python3 scripts/readiness.py` to detect a changed or incomplete snapshot.
The source archive excludes `.git`, `.lake`, dependency checkouts and symlinks.
