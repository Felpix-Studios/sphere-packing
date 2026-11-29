# Dimension 7 part of the unified build. build.sh sources this file after the replay objects exist.
# It runs build_d7.sh, which builds the D7 programs into bin/ with its own object folder bin/obj_d7:
# verify_d7 (+ _ndebug), endpoint_d7, check_d7_global_passage, test_controls_d7, test_geometry_d7,
# test_digest_controls_d7, run_d7.
sh "$HERE/build_d7.sh"
D7_OBJ="$HERE/bin/obj_d7/d7.o"
