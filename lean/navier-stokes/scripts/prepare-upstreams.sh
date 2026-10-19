#!/usr/bin/env bash
# Replay the reviewed compatibility patches; never reset or replace upstream files.
set -euo pipefail

ns_package_dir="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
ns_project_dir="$(cd -- "$ns_package_dir/../mettapedia" && pwd)"
ns_upstream_dir="$ns_project_dir/.lake/packages/EulerBlowup"
ns_expected_rev=d0124689230b58b4f86e7b90ac59de06404b3b6b

if [[ "$(git -C "$ns_upstream_dir" rev-parse HEAD)" != "$ns_expected_rev" ]]; then
  echo 'EulerBlowup revision differs from the reviewed pin; review the patch before continuing.' >&2
  exit 1
fi

for ns_patch_name in euler-blowup-lean-4.34.patch euler-blowup-potential-lean-4.34.patch; do
  ns_patch="$ns_package_dir/patches/$ns_patch_name"
  if git -C "$ns_upstream_dir" apply --reverse --check "$ns_patch" 2>/dev/null; then
    echo "$ns_patch_name already applied."
  elif git -C "$ns_upstream_dir" apply --check "$ns_patch"; then
    git -C "$ns_upstream_dir" apply "$ns_patch"
    echo "Applied $ns_patch_name."
  else
    echo "$ns_patch_name does not apply cleanly; that patch was not applied." >&2
    exit 1
  fi
done

apply_pinned_patches() {
  local ns_name="$1" ns_pin="$2"
  shift 2
  local ns_dir="$ns_project_dir/.lake/packages/$ns_name"
  if [[ "$(git -C "$ns_dir" rev-parse HEAD)" != "$ns_pin" ]]; then
    echo "$ns_name revision differs from the reviewed pin; review its patches before continuing." >&2
    return 1
  fi
  local ns_patch_name ns_patch
  for ns_patch_name in "$@"; do
    ns_patch="$ns_package_dir/patches/$ns_patch_name"
    if git -C "$ns_dir" apply --reverse --check "$ns_patch" 2>/dev/null; then
      echo "$ns_patch_name already applied."
    elif git -C "$ns_dir" apply --check "$ns_patch"; then
      git -C "$ns_dir" apply "$ns_patch"
      echo "Applied $ns_patch_name."
    else
      echo "$ns_patch_name does not apply cleanly; that patch was not applied." >&2
      return 1
    fi
  done
}

apply_pinned_patches CKN 381d658ead0f03a18361965cc0427ce3fa5844ab \
  ckn-lean-4.34.patch
apply_pinned_patches CIVAxisymmetric 9f539dc7bf7ddd414d3ef81df539e1bef229f681 \
  civ-axisymmetric-lean-4.34.patch
