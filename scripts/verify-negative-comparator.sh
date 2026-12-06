#!/usr/bin/env bash
set -euo pipefail

submission=$(realpath "$1")
submitted_toolchain=$(realpath "$2")
work_dir=$(realpath "$3")
script_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
toolchain='leanprover/lean4:v4.35.0'
mathlib_commit='56a005855ea17e0b0958f73ec801ae140b0a1679'

test "$(cat "$submitted_toolchain")" = "$toolchain"
python3 "$script_dir/build-negative-fixture.py" "$submission" "$work_dir/project" > "$work_dir/imports.txt"
cd "$work_dir/project"
printf '%s\n' "$toolchain" > lean-toolchain
cat > lakefile.toml <<EOF
name = "pc005156_negative_comparator"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "$mathlib_commit"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
EOF

if ! command -v bwrap > /dev/null; then
  sudo apt-get update
  sudo apt-get install --no-install-recommends -y bubblewrap
fi
sandbox_args=()
if bwrap --ro-bind / / --dev /dev --proc /proc --unshare-all --die-with-parent --new-session -- /bin/true; then
  bwrap --version
  printf 'Comparator execution: bubblewrap isolation\n'
else
  printf 'Comparator execution: trusted input on a fresh GitHub runner without bubblewrap\n'
  sandbox_args+=(--inadvisably-no-sandbox)
fi

export ELAN_HOME="$work_dir/elan"
curl --fail --silent --show-error --location --retry 3 \
  https://raw.githubusercontent.com/leanprover/elan/v4.5.0/elan-init.sh \
  --output "$work_dir/elan-init.sh"
sh "$work_dir/elan-init.sh" --no-modify-path --default-toolchain none -y
"$ELAN_HOME/bin/elan" toolchain install "$toolchain"
lean_bin=$(dirname -- "$("$ELAN_HOME/bin/elan" which lean)")
# Lake binds this exact release into the sandbox. Resolve Lean through its real bin directory.
export PATH="$lean_bin:$PATH"
lean --version | tee "$work_dir/lean-version.txt"
lake --version

MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$mathlib_commit"
test "$(cat .lake/packages/mathlib/lean-toolchain)" = "$toolchain"
test -s lake-manifest.json
mapfile -t modules < "$work_dir/imports.txt"
lake exe cache get "${modules[@]}"

printf 'Mathlib commit: %s\n' "$mathlib_commit"
printf 'Solution.lean SHA-256: %s\n' "$(sha256sum Solution.lean | cut -d' ' -f1)"
printf 'Challenge fixture SHA-256: %s\n' "$(sha256sum Challenge.lean | cut -d' ' -f1)"
printf 'Comparator config:\n'
cat comparator.json

lake env lean Solution.lean 2>&1 | tee "$work_dir/compile.txt"
grep -Fx "'sublinear_frequency_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]" \
  "$work_dir/compile.txt"

set +e
timeout 1800 lake comparator "--config=$PWD/comparator.json" "${sandbox_args[@]}" 2>&1 | tee "$work_dir/comparator.txt"
comparator_status=${PIPESTATUS[0]}
set -e
printf 'Comparator exit code: %s\n' "$comparator_status" | tee -a "$work_dir/comparator.txt"
test "$comparator_status" -eq 0
grep -Fx 'Your solution is okay!' "$work_dir/comparator.txt"
