import SparseTree
import SparseCells
import FirstCheckpointCover
import ConstructiveRecovery
import AllSemiprimes
import RationalLane

/-! Kernel dependencies of the constructive sieve results. -/

#print axioms Antiprime.SparseTree.covering_leaf
#print axioms Antiprime.SparseTree.balanced_cover

#print axioms Antiprime.SparseCells.terminal_bound
#print axioms Antiprime.SparseCells.terminal_bound_symmetric

#print axioms Antiprime.FirstCheckpointCover.center_of_excess
#print axioms Antiprime.FirstCheckpointCover.scan_sound
#print axioms Antiprime.FirstCheckpointCover.scan_complete
#print axioms Antiprime.FirstCheckpointCover.cell_complete

#print axioms Antiprime.ConstructiveRecovery.publicCap_bounds
#print axioms Antiprime.ConstructiveRecovery.scan_of_normalized_bound
#print axioms Antiprime.ConstructiveRecovery.solve_sound
#print axioms Antiprime.ConstructiveRecovery.solve_complete

#print axioms Antiprime.AllSemiprimes.cut_bounds
#print axioms Antiprime.AllSemiprimes.solve_sound
#print axioms Antiprime.AllSemiprimes.solve_complete
#print axioms Antiprime.AllSemiprimes.getPairs_complete

#print axioms Antiprime.RationalLane.pair_unique
#print axioms Antiprime.RationalLane.reconstruct_spec
#print axioms Antiprime.RationalLane.decode_sound
#print axioms Antiprime.RationalLane.lane
#print axioms Antiprime.RationalLane.integer_lane

/-! Executable checks through the public entry point. -/
#eval Antiprime.AllSemiprimes.getPairs 33431
#eval Antiprime.AllSemiprimes.getPairs 49
#eval Antiprime.AllSemiprimes.getPairs 13
