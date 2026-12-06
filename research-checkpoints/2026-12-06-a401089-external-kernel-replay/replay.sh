#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
here=$PWD
archive="$PWD/../2026-12-06-a401089-clean-build-and-source-audit"
target_list=(odd_formula residues_two_four residue_six residue_zero source_cases_exhaustive)
bin=$(dirname -- "$(readlink -f -- "${LEAN_BIN:-$(command -v lean)}")")
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -eq 1 ]; then
    compiled=$(readlink -f -- "$1")
else
    test "$#" -eq 0
    python3 -BS "$archive/scripts/extract_verified_sources.py" "$tmp/src" >"$tmp/extract.txt"
    python3 -BS "$archive/scripts/build_and_audit_olean.py" "$tmp/src" "$tmp/work" --lean "$bin/lean" --jobs 3 >"$tmp/build.txt"
    compiled="$tmp/work/build"
fi
export PATH="$bin:$PATH" LEAN_PATH="$compiled" LEAN_ABORT_ON_PANIC=1
cd "$tmp"
cp "$here/ExactSourceCounts.lean" .
"$bin/lean" -DwarningAsError=true ExactSourceCounts.lean | diff -u "$here/certificates/literal-counts.txt" -
for i in "${!target_list[@]}"; do target_list[i]="A401089.SourceFormula.${target_list[i]}"; done
leanexport SourceFormula -- A401089.PentagonCardinality.a401089 A401089.PentagonCardinality.a401089_at_phase "${target_list[@]}" >theorems.ndjson
{
    sha256sum theorems.ndjson
    python3 -BS "$here/check_export.py" theorems.ndjson
    cat > nanoda.json <<'JSON'
{"use_stdin":false,"export_file_path":"theorems.ndjson","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":true,"num_threads":2,"nat_extension":true,"string_extension":true}
JSON
    nanoda_bin nanoda.json >nanoda.txt 2>&1
    printf '%s\n' 'nanoda: PASS'
    for spec in 'lean4lean --import' 'leanchecker-paranoid --silent --from-export' 'con-leche' 'con-ron' 'leanchecker --silent --from-export'; do
        read -r -a args <<<"$spec"
        "${args[@]}" theorems.ndjson >"${args[0]}.txt" 2>&1
        printf '%s: PASS\n' "${args[0]}"
    done
} > replay.txt
diff -u "$here/certificates/replay.txt" replay.txt
cat replay.txt
