#!/bin/sh
# Build every C++ part of the D4 package check, in dependency order.
#   sh verify/cpp/build.sh
# graph (bin/d4graph and bin/libd4graph.a), d4base (steps 1 to 5; steps 4 and 5 link the census library of graph),
# slack (step 26, when slack/build.sh exists), driver (bin/d4_run_all).
set -eu
HERE=$(cd "$(dirname "$0")" && pwd)
sh "$HERE/graph/build.sh"
sh "$HERE/graph/build.sh" lib
sh "$HERE/d4base/build.sh"
if [ -f "$HERE/slack/build.sh" ]; then
  sh "$HERE/slack/build.sh"
else
  echo "NOTE: slack/build.sh not found: step 26 is not built and its row of the driver will fail" >&2
fi
sh "$HERE/driver/build.sh"
echo "BUILD ALL OK"
