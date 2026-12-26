#!/bin/sh
# Exports the main results with everything on which they depend, and checks the export with nanoda,
# an external type checker for Lean 4. Needs `leanexport` (lean4export) and `nanoda_bin` on the path.
# The export file has several hundred MB. Run from the directory of the Lake project, after `lake build`.
set -e
lake env leanexport Pronic Gaps.Results -- \
  Pronic.proposition_2_1 Pronic.lemma_2_2 Pronic.proposition_2_3 Pronic.proposition_2_4 \
  Pronic.proposition_2_5 Pronic.lemma_2_6 Pronic.lemma_2_7 Pronic.pronic_double_zero_bound \
  Pronic.proposition_4_4 Pronic.corollary_4_5_live Pronic.theorem_4_6 Pronic.corollary_4_7 \
  Pronic.exists_live_square_adjacent Pronic.proposition_7_2 \
  Pronic.real_slice Pronic.core_annulus Pronic.nonzero_root_closure Pronic.isPronic_of_isConnected \
  Pronic.nonpronic_components Pronic.theorem_B_interior Pronic.theorem_C Pronic.theorem_D_i \
  Pronic.theorem_D_i_active \
  Pronic.A_subset_D Pronic.interval_subset_A Pronic.pronic_lower_bound \
  Pronic.pronic_core Pronic.theorem_A_large Pronic.theorem_B_of Pronic.corollary_1_1_of \
  Pronic.realPoints_of Pronic.Gaps.theorem_E Pronic.Gaps.theorem_D_all Pronic.Gaps.corollary_1_2_of \
  Pronic.Gaps.corollary_1_3 > pronic.export
nanoda_bin scripts/nanoda.json
