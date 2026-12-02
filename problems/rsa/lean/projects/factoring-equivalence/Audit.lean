import FactoringEquivalence

/-! Axiom audit: each public theorem depends only on `propext`, `Classical.choice`,
    `Quot.sound` — no `sorry`, no `native_decide`, no custom axioms. -/

#print axioms RSA.FactoringEquivalence.collision_count
#print axioms RSA.FactoringEquivalence.collision_decode
#print axioms RSA.FactoringEquivalence.totient_sum
#print axioms RSA.FactoringEquivalence.totient_decode
#print axioms RSA.FactoringEquivalence.empty_window
#print axioms RSA.FactoringEquivalence.window_decode
#print axioms RSA.FactoringEquivalence.pillai_eq_collision
#print axioms RSA.FactoringEquivalence.gap_sum
#print axioms RSA.FactoringEquivalence.factors_from_sum
#print axioms RSA.FactoringEquivalence.dist_exclude
#print axioms RSA.FactoringEquivalence.dist_width
#print axioms RSA.FactoringEquivalence.intersection_sound
#print axioms RSA.FactoringEquivalence.singleton_recovery
#print axioms RSA.FactoringEquivalence.isolating_q_is_factoring
#print axioms RSA.FactoringEquivalence.dist_diameter
#print axioms RSA.FactoringEquivalence.dist_diameter_small
#print axioms RSA.FactoringEquivalence.hilo_narrows
#print axioms RSA.FactoringEquivalence.hilo_halving
