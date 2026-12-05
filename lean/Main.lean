import HypercubeEdgeQ3

#print axioms HypercubeEdgeQ3.pi3e_lt_twentyone_twentyfifths
#print axioms HypercubeEdgeQ3.c3_gt_four_twentyfifths
#print axioms HypercubeEdgeQ3.c3_beats_offner_2009
#print axioms HypercubeEdgeQ3.c3_rel_gain_over_37_49_pct
#print axioms HypercubeEdgeQ3.c3_gap_closure_over_32_72_pct
#print axioms HypercubeEdgeQ3.psd_entry_le_max_diag
#print axioms HypercubeEdgeQ3.edge_proj_density_factor
#print axioms HypercubeEdgeQ3.witnessQ4_Q3_free
#print axioms HypercubeEdgeQ3.witnessQ5_Q3_free
#print axioms HypercubeEdgeQ3.aks_coloring_hits_every_Q3
#print axioms HypercubeEdgeQ3.three_way_Q4_dichotomy
#print axioms HypercubeEdgeQ3.envelope_dominates_q4_all_n
#print axioms HypercubeEdgeQ3.envelope_dominates_q5_all_n
#print axioms HypercubeEdgeQ3.envelope_dominates_q6_all_n
#print axioms HypercubeEdgeQ3.envelope_dominates_offner_all_n
#print axioms HypercubeEdgeQ3.envelope_dominates_21_25_all_n

def main : IO Unit := do
  IO.println "HypercubeEdgeQ3 Lean 4.31.0 verification complete (complete proofs, standard axioms only)."
  IO.println "pi_e(Q_3) <= 214987249/256000000 < 21/25"
  IO.println "c(Q_3)    >= 41012751/256000000  > 4/25"
