import RSA

/- Executable arithmetic and residue-partition checks for this edition. -/
#guard RSA.ToothCounts.arithmeticReplay
#guard RSA.ToothCounts.splitBases.all (fun r => RSA.ToothCounts.splitTableOK r true)
#guard RSA.ToothCounts.inertBases.all (fun r => RSA.ToothCounts.splitTableOK r false)
#guard RSA.ToothModels.notebookProbabilityChecks
#print axioms RSA.ToothGeometry.triangle_double
#print axioms RSA.ToothModels.erased_wedge
#print axioms RSA.ToothLayers.conjugate_offset
#print axioms RSA.ToothPrefix.exact_midpoint
#print axioms RSA.ToothCatalogue.decodeCut_correct
#print axioms RSA.ToothMidpoint.unit_lift
#print axioms RSA.ToothMidpoint.two_lift
#print axioms RSA.ToothLayers.unique_in_ball
#print axioms RSA.ToothCertificate.regular_table
#print axioms RSA.ToothCertificate.occupied_cells
#print axioms RSA.ToothCertificate.false_depths
#print axioms RSA.ToothCounts.survivor_share
#print axioms RSA.ToothCases.labeled_products
#print axioms RSA.ToothCases.three_first_centers
#print axioms RSA.ToothCases.paired_relation

#print axioms RSA.ToothCases.earlier_products

#print axioms RSA.ToothLayers.crt_pair
#print axioms RSA.ToothLayers.crt_unique
#print axioms RSA.ToothIdentities.first_center_iff
#print axioms RSA.ToothModels.band_ratio

#print axioms RSA.ToothCounts.periodic_lower
#print axioms RSA.ToothCounts.count_as_filter

#print axioms RSA.ToothIdentities.probe_budget
#print axioms RSA.ToothPrefix.ordered_unique
#print axioms RSA.ToothModels.quotient_cutoff
