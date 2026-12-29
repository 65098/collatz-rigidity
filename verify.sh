#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
(cd External && sha256sum --check --quiet originals.sha256)
(cd Snapshot && sha256sum --check --quiet ../snapshot.sha256)
diff -u <(cut -c67- snapshot.sha256 | LC_ALL=C sort) <(ls -1 Snapshot | grep '\.lean$' | LC_ALL=C sort)
diff -u <(find Snapshot Proofs -name '*.lean' -printf '%p\n' | sed -e 's|^Snapshot/||' -e 's/\.lean$//' -e 's|/|.|g' | LC_ALL=C sort) <(sed -n 's/^import //p' CollatzResearch.lean | LC_ALL=C sort)
sha256sum --check --quiet PaperI/sources.sha256
lake build
lake env lean Audit.lean
python3 audit_index.py
lake env python3 audit_examples.py
lake env python3 audit_support.py
