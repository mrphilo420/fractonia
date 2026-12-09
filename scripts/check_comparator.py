#!/usr/bin/env python3
"""Reference checker for the paper-to-Lean comparator.

This is not a Lean kernel replay. It checks that every mapped preprint,
module, declaration, and saved audit still exists, and that the status labels
are internally consistent.
"""
from __future__ import annotations

import json
import re
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
COMPARATOR = ROOT / "comparator.json"
DECL_RE = re.compile(r"^\s*(theorem|lemma|def|abbrev)\s+([A-Za-z0-9_']+)\b", re.M)
ALLOWED_STATUS = {
    "formalized",
    "formalized_no_saved_audit",
    "partial",
    "conditional",
    "abstract",
}


def main() -> int:
    errors: list[str] = []
    if not COMPARATOR.is_file():
        print(f"FAIL: missing {COMPARATOR}")
        return 1

    data = json.loads(COMPARATOR.read_text(encoding="utf-8"))
    for key in ("schema", "project", "preprints", "lean", "permitted_axioms",
                "claims", "not_formalized"):
        if key not in data:
            errors.append(f"missing top-level key: {key}")
    if errors:
        return report(errors, Counter())

    # Preprints.
    paper_ids: set[str] = set()
    for paper in data["preprints"]:
        paper_ids.add(paper["id"])
        path = ROOT / paper["path"]
        if not path.is_file():
            errors.append(f"missing preprint: {paper['path']}")

    # Lean pins and module roots.
    toolchain = (ROOT / "lean" / "lean-toolchain")
    if not toolchain.is_file():
        errors.append("missing lean/lean-toolchain")
    elif toolchain.read_text(encoding="utf-8").strip() != data["lean"]["toolchain"]:
        errors.append(
            "lean/lean-toolchain does not match comparator.json "
            f"({toolchain.read_text(encoding='utf-8').strip()!r} != "
            f"{data['lean']['toolchain']!r})"
        )
    for root in data["lean"].get("module_roots", []):
        if not (ROOT / "lean" / root).is_dir():
            errors.append(f"missing Lean module root: lean/{root}")

    counts: Counter[str] = Counter()
    for claim in data["claims"]:
        cid = claim.get("id", "<no id>")
        status = claim.get("status")
        counts[status] += 1
        if status not in ALLOWED_STATUS:
            errors.append(f"{cid}: unknown status {status!r}")
        if claim.get("paper") not in paper_ids:
            errors.append(f"{cid}: unknown paper id {claim.get('paper')!r}")

        module = ROOT / "lean" / claim.get("module", "")
        if not module.is_file():
            errors.append(f"{cid}: missing module lean/{claim.get('module')}")
            continue
        source = module.read_text(encoding="utf-8")
        found = {m.group(2) for m in DECL_RE.finditer(source)}

        declarations = claim.get("declarations", [])
        if not declarations:
            errors.append(f"{cid}: no declarations listed")
        for declaration in declarations:
            short = declaration.split(".")[-1]
            if short not in found:
                errors.append(
                    f"{cid}: declaration {declaration!r} not found in "
                    f"lean/{claim['module']}"
                )

        audit = claim.get("audit")
        if status == "formalized" and not audit:
            errors.append(f"{cid}: status 'formalized' requires an audit")
        if status == "formalized_no_saved_audit" and audit:
            errors.append(
                f"{cid}: status 'formalized_no_saved_audit' must have audit=null"
            )
        if audit:
            audit_path = ROOT / "lean" / audit
            if not audit_path.is_file():
                errors.append(f"{cid}: missing audit lean/{audit}")
            else:
                audit_text = audit_path.read_text(encoding="utf-8")
                for declaration in declarations:
                    short = declaration.split(".")[-1]
                    if short not in audit_text:
                        errors.append(
                            f"{cid}: {short!r} not found in lean/{audit}"
                        )

    for item in data["not_formalized"]:
        if item.get("paper") not in paper_ids:
            errors.append(
                f"{item.get('id', '<no id>')}: unknown paper id "
                f"{item.get('paper')!r}"
            )

    return report(errors, counts)


def report(errors: list[str], counts: Counter[str]) -> int:
    total = sum(counts.values())
    print(f"Comparator rows: {total}")
    for status in sorted(counts):
        print(f"  {status}: {counts[status]}")
    if errors:
        print(f"\nFAIL: {len(errors)} problem(s)")
        for error in errors:
            print(f"  - {error}")
        return 1
    print("\nPASS: all preprint paths, modules, declarations, and audits resolve")
    return 0


if __name__ == "__main__":
    sys.exit(main())
