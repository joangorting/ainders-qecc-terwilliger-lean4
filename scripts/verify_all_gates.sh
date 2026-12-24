#!/usr/bin/env bash
# Copyright (c) 2026 Anders Houlberg. All rights reserved.
# Released under MIT license as described in the file LICENSE.
set -euo pipefail
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH || true

# Verification protocol (preliminary Gate 0 followed by six verification gates,
# Gates 1-6 with Gate 6A and Gate 6B) across three distinct Lean 4 kernel
# implementations (official Lean 4 kernel via lake build & leanchecker --fresh,
# nanoda_bin, and con-ron --verified) plus local unsandboxed lake comparator
# statement-equivalence matching against isolated Challenge.lean.
#
# Supports macOS (/usr/bin/time -l) and Linux (/usr/bin/time -v or fallback).
#
# Note on comparator.json: the shipped repo/comparator.json retains
# "enable_nanoda": true for standard Linux bwrap invocation. To avoid running
# nanoda_bin redundantly (and to capture full dependency printing in Gate 5),
# this script runs nanoda_bin directly on solution.ndjson in Gate 5 and con-ron
# --verified in Gate 6A, then runs lake comparator --inadvisably-no-sandbox
# with external_kernels: {} in Gate 6B to verify Challenge vs. Solution theorem
# statement equivalence using the official Lean kernel.

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd -P)"
FORCE=0
if [ "${1:-}" = "--force" ]; then
  FORCE=1
  shift
fi
RAW_OUT="${1:-$ROOT/../verify_local}"
CAND_OUT="$(python3 - "$ROOT" "$RAW_OUT" <<'PY'
import os, pathlib, sys
root = os.path.realpath(os.path.abspath(sys.argv[1]))
raw = os.path.abspath(sys.argv[2])
# Collect real filesystem identities of root and all its ancestors
root_and_ancestors = []
cur = root
while True:
    root_and_ancestors.append(cur)
    nxt = os.path.dirname(cur)
    if nxt == cur:
        break
    cur = nxt
# Walk up from raw until an existing path is found, preserving trailing components
probe = raw
tail = []
while not os.path.exists(probe):
    parent = os.path.dirname(probe)
    if parent == probe:
        break
    tail.append(os.path.basename(probe))
    probe = parent
resolved_anchor = os.path.realpath(probe)
# Check whether probe itself is root or any ancestor of root (e.g. --force "$ROOT/..")
# or whether any ancestor of probe is samefile as root (e.g. REPO/not-existing on case-insensitive APFS)
if not tail:
    for anc in root_and_ancestors:
        if os.path.samefile(resolved_anchor, anc):
            sys.stderr.write(f"ERROR: Refusing to use repository directory or ancestor as output: {raw}\n")
            sys.exit(1)
chk = resolved_anchor
while True:
    if os.path.samefile(chk, root):
        sys.stderr.write(f"ERROR: Refusing to use repository directory or descendant as output: {raw}\n")
        sys.exit(1)
    nxt = os.path.dirname(chk)
    if nxt == chk:
        break
    chk = nxt
print(os.path.join(resolved_anchor, *reversed(tail)) if tail else resolved_anchor)
PY
)"
if [ -e "$CAND_OUT" ]; then
  if [ "$FORCE" -ne 1 ]; then
    echo "ERROR: Output directory already exists. Pass --force or specify a new output directory." >&2
    exit 1
  fi
  if [ -n "$(ls -A "$CAND_OUT")" ] && [ ! -f "$CAND_OUT/summary.log" ]; then
    echo "ERROR: Refusing to delete non-empty directory without summary.log: $CAND_OUT" >&2
    exit 1
  fi
fi
rm -rf "$CAND_OUT"
mkdir -p "$CAND_OUT"
OUT="$(cd "$CAND_OUT" && pwd -P)"

TMP_WORK="$(mktemp -d)"
trap 'rm -rf "$TMP_WORK"' EXIT

run_timed() {
  if [ "$(uname -s)" = "Darwin" ] && [ -x /usr/bin/time ]; then
    /usr/bin/time -l "$@"
  elif [ -x /usr/bin/time ] && /usr/bin/time -v true >/dev/null 2>&1; then
    /usr/bin/time -v "$@"
  else
    time "$@"
  fi
}

cd "$ROOT"
if [ -n "${LEAN_TOOLCHAIN_DIR:-}" ]; then
  TOOLCHAIN_DIR="$LEAN_TOOLCHAIN_DIR"
elif [ -d "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0" ]; then
  TOOLCHAIN_DIR="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
elif command -v lean >/dev/null 2>&1; then
  TOOLCHAIN_DIR="$(cd "$ROOT" && lean --print-prefix)"
else
  echo "ERROR: Lean v4.36.0 toolchain not found. Set LEAN_TOOLCHAIN_DIR or install via elan." >&2
  exit 1
fi
TOOLCHAIN="$TOOLCHAIN_DIR/bin"
export PATH="$TOOLCHAIN:$PATH"
if ! "$TOOLCHAIN/lean" --version | grep -Eq '^Lean \(version 4\.36\.0,'; then
  echo "ERROR: Expected Lean 4.36.0, found: $("$TOOLCHAIN/lean" --version)" >&2
  exit 1
fi

echo "=== [0/6] Dependency check, tool provenance, manifest check, pre-gate hashes, schema & offline checks ==="
if [ ! -d "$ROOT/.lake/packages" ]; then
  echo "Fetching pinned Lake dependencies and prebuilt Mathlib cache (lake exe cache get)..."
  "$TOOLCHAIN/lake" exe cache get
fi
{
  echo "# Lean / External Kernel Tool Provenance"
  echo "# All six binaries are bundled with the leanprover/lean4:v4.36.0 toolchain distribution."
  "$TOOLCHAIN/lean" --version
  "$TOOLCHAIN/lake" --version
  echo ""
  echo "# Binary SHA-256 Hashes (basenames)"
  for bin in lean lake leanchecker leanexport nanoda_bin con-ron; do
    h="$(shasum -a 256 "$TOOLCHAIN/$bin" | awk '{print $1}')"
    echo "$h  $bin"
  done
  echo ""
  echo "# .lake/packages Git Revisions (checked against lake-manifest.json)"
} > "$OUT/tool_versions.log"

python3 - "$ROOT" >> "$OUT/tool_versions.log" <<'PY'
import json, pathlib, subprocess, sys
def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)
root = pathlib.Path(sys.argv[1])
manifest = json.loads((root / "lake-manifest.json").read_text())
pkgs_expected = {p["name"]: p["rev"] for p in manifest.get("packages", [])}
pkgs_dir = root / ".lake" / "packages"
found = {}
for p in sorted(pkgs_dir.iterdir(), key=lambda x: x.name):
    if (p / ".git").exists():
        rev = subprocess.check_output(["git", "-C", str(p), "rev-parse", "HEAD"], text=True).strip()
        dirty = len(subprocess.check_output(["git", "-C", str(p), "status", "--porcelain"], text=True).splitlines())
        found[p.name] = (rev, dirty)
        require(p.name in pkgs_expected, f"Unexpected package {p.name} not in lake-manifest.json")
        require(rev == pkgs_expected[p.name], f"Rev mismatch for {p.name}: {rev} != {pkgs_expected[p.name]}")
        require(dirty == 0, f"Dirty package {p.name}: {dirty} files")
        print(f"{p.name}  {rev}  manifest_match=OK  dirty_files={dirty}")
require(set(found.keys()) == set(pkgs_expected.keys()), f"Package set mismatch: {set(found)} != {set(pkgs_expected)}")
print(f"MANIFEST_DEPENDENCY_CHECK: PASS ({len(found)}/{len(pkgs_expected)} packages match lake-manifest.json)")
PY

(cd "$ROOT" && find . -not -path "./.lake*" -not -path "./.git" -not -path "./.git/*" -type f | LC_ALL=C sort | xargs shasum -a 256) > "$OUT/source_sha256_before.txt"

UV="${UV_BIN:-$(command -v uv 2>/dev/null || echo "$HOME/.local/bin/uv")}"
if [ -n "$UV" ] && [ -x "$UV" ]; then
  "$UV" run --with pyyaml --with jsonschema python3 - "$ROOT/formalization.yaml" "$ROOT/docs/v0.4.schema.json" <<'PYEOF' | tee "$OUT/formalization_schema_check.log"
import json, pathlib, sys, yaml, jsonschema
doc = yaml.safe_load(pathlib.Path(sys.argv[1]).read_text())
schema = json.loads(pathlib.Path(sys.argv[2]).read_text())
jsonschema.validate(instance=doc, schema=schema)
print("FORMALIZATION_V04_SCHEMA_CHECK: PASS (formalization.yaml)")
PYEOF
else
  python3 - "$ROOT/formalization.yaml" "$ROOT/docs/v0.4.schema.json" <<'PYEOF' | tee "$OUT/formalization_schema_check.log"
import json, pathlib, sys, yaml, jsonschema
doc = yaml.safe_load(pathlib.Path(sys.argv[1]).read_text())
schema = json.loads(pathlib.Path(sys.argv[2]).read_text())
jsonschema.validate(instance=doc, schema=schema)
print("FORMALIZATION_V04_SCHEMA_CHECK: PASS (formalization.yaml)")
PYEOF
fi

python3 "$SCRIPT_DIR/check_offline_metadata.py" 2>&1 | tee "$OUT/offline_metadata_check.log"
echo "GATE_0_SCHEMA_AND_PREHASH: PASS" | tee -a "$OUT/summary.log"

echo "=== [1/6] Clean project build (prebuilt Mathlib deps): lake --wfail build Solution QECC ==="
rm -rf "$ROOT/.lake/build"
run_timed "$TOOLCHAIN/lake" --wfail build Solution QECC 2>&1 | tee "$OUT/lake_build.log"
echo "GATE_1_LAKE_CLEAN_BUILD: PASS" | tee -a "$OUT/summary.log"

echo "=== [2/6] #print axioms gate ==="
run_timed "$TOOLCHAIN/lake" env "$TOOLCHAIN/lean" "$SCRIPT_DIR/CheckAxioms.lean" 2>&1 | tee "$OUT/axioms.log"
python3 - "$OUT/axioms.log" <<'PY' | tee -a "$OUT/axioms.log"
import pathlib, re, sys
def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)
txt = pathlib.Path(sys.argv[1]).read_text()
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = {
    "QECC.no_pure_qecc_25_1_10",
    "QECC.no_qecc_20_11_7",
    "QECC.no_qecc_20_3658_4",
    "QECC.no_qecc_22_1500_5",
    "QECC.no_qecc_22_54000_3",
}
found = {}
for line in txt.splitlines():
    m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line.strip())
    if m:
        found[m.group(1)] = {x.strip() for x in m.group(2).split(",") if x.strip()}
require(set(found.keys()) == expected, f"Expected {expected}, got {found}")
for k, v in found.items():
    require(not (v - allowed), f"Forbidden axioms for {k}: {v - allowed}")
print("AXIOM GATE PASS:", {k: sorted(v) for k, v in sorted(found.items())})
PY
echo "GATE_2_AXIOMS: PASS" | tee -a "$OUT/summary.log"

echo "=== [3/6] leanchecker --fresh -v Solution ==="
run_timed "$TOOLCHAIN/lake" env "$TOOLCHAIN/leanchecker" --fresh -v Solution 2>&1 | tee "$OUT/leanchecker_fresh.log"
echo "GATE_3_LEANCHECKER_FRESH: PASS (exit 0)" | tee -a "$OUT/leanchecker_fresh.log" "$OUT/summary.log"

echo "=== [4/6] Isolated Challenge compile + leanexport (Challenge & Solution) ==="
"$TOOLCHAIN/lake" env python3 - "$ROOT" "$OUT" "$TOOLCHAIN_DIR" "$TMP_WORK" <<'PY'
import os, pathlib, re, secrets, json, sys
def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)
root, out, prefix, tmpw = map(pathlib.Path, sys.argv[1:5])
root = root.resolve()
cfg = json.loads((root / "comparator.json").read_text())
names = cfg["theorem_names"]
axs = cfg["permitted_axioms"]
t = (prefix / "src/lean/lake/Lake/CLI/Check.lean").read_text()
s = t.split("def primitiveTargets", 1)[1].split("def builtinTargets", 1)[0]
prims = re.findall(r"^\s*``([A-Za-z0-9._]+),?\s*$", s, re.M)
require(len(prims) == 26, f"Unexpected primitives count: {len(prims)}")
allnames = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names, *axs, *prims]
(out / "targets.txt").write_text("\n".join(allnames) + "\n")
alias = "IsolatedQECC" + secrets.token_hex(8)
(out / "alias.txt").write_text(alias + "\n")
local_cfg = dict(cfg)
local_cfg["challenge_module"] = alias + ".Challenge"
local_cfg.pop("enable_nanoda", None)
local_cfg["external_kernels"] = {}
(out / "local_comparator.json").write_text(json.dumps(local_cfg, indent=2) + "\n")
paths = [p for p in os.environ["LEAN_PATH"].split(":") if p and str(root / ".lake/build") not in p]
(tmpw / "deps.path").write_text(":".join([str(prefix / "lib/lean"), *paths]) + "\n")
print(f"Prepared {len(allnames)} export targets; isolated Challenge alias={alias}")
PY

alias="$(cat "$OUT/alias.txt")"
targets=()
while IFS= read -r line; do targets+=("$line"); done < "$OUT/targets.txt"
mkdir -p "$TMP_WORK/$alias"

(
  cd "$ROOT"
  export LEAN_PATH="$(cat "$TMP_WORK/deps.path")"
  "$TOOLCHAIN/lean" -o "$TMP_WORK/$alias/Challenge.olean" "Challenge.lean" 2>&1 | tee "$OUT/challenge_compile.log"
  export LEAN_PATH="$TMP_WORK:$LEAN_PATH"
  "$TOOLCHAIN/leanexport" "$alias.Challenge" -- "${targets[@]}" > "$OUT/challenge.ndjson"
)
"$TOOLCHAIN/lake" env "$TOOLCHAIN/leanexport" Solution -- "${targets[@]}" > "$OUT/solution.ndjson"
ls -lh "$OUT/challenge.ndjson" "$OUT/solution.ndjson" | awk '{print $5, $9}' | sed "s|$OUT/||g"
echo "GATE_4_ISOLATED_CHALLENGE_AND_EXPORT: PASS" | tee -a "$OUT/summary.log"

echo "=== [5/6] nanoda_bin on solution.ndjson (strict allowlist, 0 errors) ==="
(
  cd "$OUT"
  python3 - "nanoda.json" "solution.ndjson" <<'PY'
import json, pathlib, sys
cfg = {
    "export_file_path": sys.argv[2],
    "use_stdin": False,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "nat_extension": True,
    "string_extension": True,
    "print_success_message": True,
    "pp_to_stdout": True,
    "print_axioms": True,
}
pathlib.Path(sys.argv[1]).write_text(json.dumps(cfg, indent=2) + "\n")
PY
  run_timed "$TOOLCHAIN/nanoda_bin" "nanoda.json" 2>&1 | tee "$OUT/nanoda.log"
)
grep -q "with no errors" "$OUT/nanoda.log"
echo "GATE_5_NANODA: PASS" | tee -a "$OUT/summary.log"

echo "=== [6/6] con-ron --verified on solution.ndjson + local unsandboxed lake comparator ==="
(
  cd "$OUT"
  run_timed "$TOOLCHAIN/con-ron" --verified --jobs=2 "solution.ndjson" 2>&1 | tee "$OUT/con_ron.log"
)
grep -qE '^con-ron: accepted [0-9]+ declarations \(--verified\)$' "$OUT/con_ron.log"
echo "GATE_6A_CON_RON: PASS" | tee -a "$OUT/summary.log"

(
  cd "$OUT"
  unset LEAN_PATH
  run_timed "$TOOLCHAIN/lake" comparator --inadvisably-no-sandbox --config "local_comparator.json" \
    --challenge-from-export "challenge.ndjson" \
    --solution-from-export "solution.ndjson" 2>&1 | tee "$OUT/comparator.log"
)
echo "GATE_6B_COMPARATOR: PASS (exit 0)" | tee -a "$OUT/comparator.log" "$OUT/summary.log"
echo "=== ALL MULTI-KERNEL VERIFICATION GATES PASSED (GATE 0 + GATES 1-6) ===" | tee -a "$OUT/summary.log"

echo "=== [Post-check] Source manifest (post-gate) immutability ==="
(cd "$ROOT" && find . -not -path "./.lake*" -not -path "./.git" -not -path "./.git/*" -type f | LC_ALL=C sort | xargs shasum -a 256) > "$OUT/source_sha256_after.txt"
diff -u "$OUT/source_sha256_before.txt" "$OUT/source_sha256_after.txt"
cp "$OUT/source_sha256_after.txt" "$OUT/source_sha256.txt"
echo "POST_CHECK_SOURCE_IMMUTABLE: PASS" | tee -a "$OUT/summary.log"
