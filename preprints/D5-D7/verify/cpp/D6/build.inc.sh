# Dimension 6 part of the unified build. build.sh sources this file after the D5 objects exist and
# before it compiles the replay objects. It does not use compile or link of build.sh (link is defined
# later there, and `link` would call the system hard-link command).
#   1. Runs build_d6.sh, which builds the D6 programs into bin/ with its own object folder bin/obj_d6:
#      verify_d6, check_d6_global_passage (+ _ndebug), test_d6_global_passage, test_d6_endpoint_transport,
#      check_d6_fresh_global_controls, test_d6_bonferroni, run_monolithic_t_d6,
#      audit_polynomial_lemma_metadata_d6, replay_fresh_d6_monolithic, d6_selftest.
#   2. Sets D6_OBJ (the D6 checker, the file that defines dims::ops6() and dimsc::stage6(), the D6 canonical
#      input parser) and DEFS=-DHAVE_D6=1, so that the shared programs of build.sh (verify_stages_transfer,
#      test_three_shell_coverage, test_guard, t_domain_controls, test_environment, test_nan_core,
#      check_endpoint, endpoint_controls) serve dimension 6 as well.
sh "$HERE/build_d6.sh"
D6_OBJ="$HERE/bin/obj_d6/d6.o $HERE/bin/obj_d6/dims6.o $HERE/bin/obj_d6/canon6.o"
DEFS="-DHAVE_D6=1"
