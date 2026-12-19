#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c --quiet SHA256SUMS
python3 -B audit/geometry.py
python3 -B audit/algebra.py
python3 -B audit/orient.py
python3 -B audit/rectangles.py
python3 -B audit/logbands.py
python3 -B audit/width.py
python3 -B audit/three.py
python3 -B audit/separator.py
python3 -B audit/group_rank.py
python3 -B audit/gaps.py
python3 -B audit/wheel.py
python3 -B audit/grid.py
python3 -B audit/flip504.py
python3 -B audit/directions.py
python3 -B audit/side504.py
python3 -B audit/five.py
python3 -B audit/hermitian.py
python3 -B audit/five_cover.py
python3 -B audit/suffix.py
python3 -B audit/linked.py
python3 -B audit/six.py
python3 -B audit/orders.py
python3 -B audit/trident.py
python3 -B audit/two_exceptions.py
python3 -B audit/rail.py
python3 -B audit/stable.py
python3 -B audit/cuts.py
python3 -B audit/boundary.py
python3 -B audit/missing.py
python3 -B audit/board24.py
python3 -B audit/pentagon_rows.py
python3 -B audit/interfaces.py
python3 -B audit/sectors.py
python3 -B audit/last_cut.py
python3 -B audit/perimeter.py
python3 -B audit/last_cut_small.py
python3 -B audit/descent.py
python3 -B audit/coverings.py
python3 -B audit/torsors_frame.py
python3 -B audit/arm_boxes.py
python3 -B audit/seams.py
python3 -B audit/path10.py
python3 -B audit/ring_check.py
python3 -B audit/gate_check.py
python3 -B audit/strip_check.py
python3 -B audit/power_check.py
python3 -B audit/grid68.py
python3 -B audit/network69.py
bash src/check.sh --all
(cd src && lake env lean ../index/Roots.lean)
(cd src && lake env lean ../index/Claims.lean) | diff -u index/Claims.txt -
(cd src && lake env lean ../index/AuditAll.lean) | diff -u logs/axioms69.log -
(cd src && lake env lean ../index/Trace66.lean) | diff -u logs/trace66.log -
(cd src && lake env lean ../index/Controls66.lean) | diff -u logs/controls66.log -
(cd src && lake env lean ../index/Trace67.lean) | diff -u logs/trace67.log -
(cd src && lake env lean ../index/Controls67.lean) | diff -u logs/controls67.log -
(cd src && lake env lean ../index/Trace68.lean) | diff -u logs/trace68.log -
(cd src && lake env lean ../index/Controls68.lean) | diff -u logs/controls68.log -
(cd src && lake env lean ../index/Trace69.lean) | diff -u logs/trace69.log -
(cd src && lake env lean ../index/Controls69.lean) | diff -u logs/controls69.log -
bash extension/check.sh
bash disks/check.sh --all
