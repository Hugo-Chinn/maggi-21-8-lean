#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
modules=(Maggi Maggi/Polar Maggi/Balls Maggi/Perimeter Maggi/Excess Maggi/Iteration Maggi/Upper Maggi/Density Maggi/Local Maggi/Frame Maggi/Theorem
  Maggi/Slab Maggi/Projection Maggi/Zoom Maggi/Graph Maggi/Identify Maggi/Kernel Maggi/Orient
  Maggi/Mean Maggi/Radial Maggi/Balance Maggi/Transfer Maggi/Waterdrop Maggi/TestField
  Maggi/Variation Maggi/Flow Maggi/Seed Maggi/Reduction Maggi/Halfspace
  Maggi/Phases Maggi/Pairs Maggi/Blowup Maggi/Sweep Maggi/Translate Maggi/Glue
  Maggi/Strip Maggi/Plane Maggi/Calibration Maggi/Multiplicity Maggi/Count
  Maggi/Isoperimetry Maggi/Foundation
  Maggi/SliceFrame Maggi/SliceFTC Maggi/SliceMeasure Maggi/FlatBV Maggi/Jacobi Maggi/AreaPath Maggi/Deform Maggi/WeakDiv Maggi/WeakGreen
  Maggi/Piola Maggi/Push Maggi/ImageBV Maggi/Reynolds Maggi/TestVolume Maggi/DualVolume Maggi/FlowCost Maggi/FromGlue
  Maggi/Dominate Maggi/ScalarMass Maggi/LocalDual Maggi/LocalPolar Maggi/BVTest Maggi/Repair Maggi/MollLip Maggi/Level
  Maggi/SelectLevel Maggi/LayerCost Maggi/WeightedBV Maggi/SourceBound Maggi/PatchBound Maggi/PatchLimit
  Maggi/ChoosePatch Maggi/Gluing Maggi/Theorem218
  Maggi/SupPerimeter Maggi/LocalAgreement Maggi/GlobalChart Maggi/Global218)
# Use one Lake environment for the entire build. Keep local outputs first.
if [[ ${1:-} != --inside-lake ]]; then
  exec lake env bash ./check.sh --inside-lake
fi
mkdir -p .lake/build/lib/lean/Maggi
export LEAN_PATH="$PWD/.lake/build/lib/lean:${LEAN_PATH:-}"
runLean=(lean)
"${runLean[@]}" --version
for mod in "${modules[@]}"; do
  echo "Checking $mod.lean"
  "${runLean[@]}" -DwarningAsError=true -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
done
echo "Checking Audit.lean"
"${runLean[@]}" -DwarningAsError=true Audit.lean
echo "PASS: all modules and Audit.lean checked with warnings treated as errors"
echo "Checking Maggi/SupExample.lean"
"${runLean[@]}" -DwarningAsError=true -o ".lake/build/lib/lean/Maggi/SupExample.olean" Maggi/SupExample.lean
echo "PASS: half-space test for supremum perimeter"
echo "Checking tests/Check306.lean"
lean -DwarningAsError=true tests/Check306.lean
echo "Checking tests/Dependencies.lean"
lean -DwarningAsError=true tests/Dependencies.lean > .lake/dependencies.tsv
head -n 1 .lake/dependencies.tsv
echo "PASS: bound counterexample and dependency inspection"
