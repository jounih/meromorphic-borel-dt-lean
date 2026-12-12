#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean --version | grep -F "version 4.36.0,"
lean -DwarningAsError=true Verify.lean
leanchecker --fresh -v Verify
echo "Fresh kernel replay passed"
