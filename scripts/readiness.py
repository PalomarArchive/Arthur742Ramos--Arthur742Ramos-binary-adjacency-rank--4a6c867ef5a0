#!/usr/bin/env python3
"""Check the recorded local submission snapshot without claiming registry acceptance."""
import hashlib
import json
import pathlib
import re
import sys

root = pathlib.Path(__file__).resolve().parents[1]
problems = []
proof_files = sorted((root / "BinaryAdjacencyRank").glob("*.lean"))
proof_files += [root / "Solution.lean", root / "BinaryAdjacencyRank.lean"]
proof_text = "\n".join(path.read_text() for path in proof_files)
for word in ("sorry", "admit", "axiom", "native_decide"):
    if re.search(r"\b" + word + r"\b", proof_text):
        problems.append("Forbidden proof-code token: " + word)
config = json.loads((root / "comparator.json").read_text())
for name in config["theorem_names"]:
    if not re.search(r"\btheorem\s+" + re.escape(name.split(".")[-1]) + r"\b", proof_text):
        problems.append("Missing Solution theorem: " + name)

status_path = root / "evidence/status-complete.json"
if not status_path.is_file():
    problems.append("The complete verification snapshot has not been recorded.")
else:
    status = json.loads(status_path.read_text())
    for group in ("source_sha256", "evidence_sha256"):
        for name, expected in status.get(group, {}).items():
            path = root / name
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != expected:
                problems.append("Snapshot mismatch: " + name)
        if not status.get(group):
            problems.append("Missing snapshot hashes: " + group)
    for name in ("build", "axiom_audit", "headline_comparison", "companion_comparison",
                 "challenge_imports", "source_requirements", "metadata_schema",
                 "canonical_intake", "license", "rendering"):
        if status.get("checks", {}).get(name, {}).get("passed") is not True:
            problems.append("Verification incomplete: " + name)
    if status.get("mathematical_targets_complete") is not True:
        problems.append("Mathematical target coverage is incomplete.")
    if status.get("human_roles_confirmed") is not True:
        problems.append("Human authorship/maintenance facts are unconfirmed.")

print(json.dumps({
    "ready": not problems,
    "scope": "locally verified Palomar submission package",
    "registered": False,
    "blockers": problems,
}, indent=2))
sys.exit(bool(problems))
