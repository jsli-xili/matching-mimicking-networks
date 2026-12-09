/-
Copyright (c) 2026 Jiashuo Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiashuo Li
-/

import MMN

/-!
# Axiom dependency audit

Lists the axiom dependencies of the main theorem interfaces and selected supporting
declarations.
-/

/-! ## Main results -/

#print axioms MMN.polynomial_size_existence
#print axioms MMN.quadratic_size_lower_bound
#print axioms MMN.deterministic_construction
#print axioms MMN.randomized_construction

-- Supporting exact and asymptotic bounds and explicit-input specifications.
#print axioms MMN.quartic_exists
#print axioms MMN.quartic_exists_uniform
#print axioms MMN.quadraticLowerBound_bipartite_padded
#print axioms MMN.quadraticLowerBound_internal
#print axioms MMN.quadratic_lower_bound_internal
#print axioms MMN.construct_deterministic_explicit
#print axioms MMN.construct_randomized_explicit

/-! ## Matching semantics and size bounds -/

#print axioms MMN.retained
#print axioms MMN.Feasible
#print axioms MMN.Equivalent
#print axioms MMN.EdgeListGraph.toGraph
#print axioms MMN.vertexBound
#print axioms MMN.vertexBound_quartic
#print axioms MMN.RandomizedQuartic.outputBound_quartic
#print axioms MMN.MMNStatement
#print axioms MMN.QuadraticLowerBound
#print axioms MMN.mmn
#print axioms MMN.quadraticLowerBound
#print axioms MMN.quadraticLowerBound_all
#print axioms MMN.quadraticLowerBound_paper
#print axioms MMN.quadratic_lower_bound
#print axioms MMN.quadraticLowerBound_asymptotic
#print axioms MMN.quadraticLowerBound_internal_asymptotic
#print axioms MMN.exists_flipTerminals
#print axioms MMN.exists_extremal
#print axioms MMN.pairing_le_of_witnesses
#print axioms MMN.bypass_repair_le_of_barrier
#print axioms MMN.actual_boundary_budget
#print axioms MMN.regular_compression_bound
#print axioms MMN.bypass_repair_bound
#print axioms MMN.gridInput_mimicker_card
#print axioms MMN.grid_exchange_card_le
#print axioms MMN.exists_base_slot_relation
#print axioms MMN.exists_tight_terminal_barrier
#print axioms MMN.exists_exchange_cut

/-! ## Explicit inputs and finite machines -/

#print axioms MMN.RandomizedQuartic.exists_explicit_representation
#print axioms MMN.RandomizedQuartic.explicitEdgeList_toGraph
#print axioms MMN.RandomizedQuartic.explicitEdgeList_length
#print axioms MMN.RandomizedQuartic.explicitInputSize_lower
#print axioms MMN.RandomizedQuartic.explicitInputSize_upper
#print axioms MMN.RandomizedQuartic.explicitGraph_parse
#print axioms MMN.RandomizedQuartic.parseMachineOutput_encode
#print axioms MMN.canonicalEdgeList_toGraph
#print axioms MMN.canonicalEdgeList_length_le
#print axioms MMN.RandomizedQuartic.FiniteAlphabetMachine
#print axioms MMN.RandomizedQuartic.BitStackTM.TM2OutputsInTimeSpace
#print axioms MMN.RandomizedQuartic.BitStackTM.bitPoly_soundness_unconditional
#print axioms MMN.RandomizedQuartic.BitStackTM.doWhile_finTM2_time_space
#print axioms MMN.Edmonds.edmondsHasPerfectMatching_iff
#print axioms MMN.Edmonds.edmondsOracleFamily_correct
#print axioms MMN.RandomizedQuartic.BitPolyEdmondsCorrect.edmondsActiveMatchingBits_spec

/-! ## Deterministic construction -/

#print axioms MMN.RandomizedQuartic.ExplicitParameterSensitive
#print axioms MMN.RandomizedQuartic.ExplicitParameterSensitiveTranslated
#print axioms MMN.RandomizedQuartic.ExplicitSingleExponential
#print axioms MMN.construct_deterministic
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.ParameterSensitiveMachineRealization
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.TranslatedParameterSensitiveMachineRealization
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.SingleExponentialMachineRealization
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.parameterSensitiveMachineRealization
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.translatedParameterSensitiveMachineRealization
#print axioms MMN.RandomizedQuartic.DeterministicMachineBounds.singleExponentialMachineRealization
#print axioms MMN.construct_parameter_sensitive
#print axioms MMN.construct_parameter_sensitive_translated
#print axioms MMN.construct_single_exponential
#print axioms MMN.stateBudget
#print axioms MMN.stateBudget_eq_sum
#print axioms MMN.stateBudget_le_exponential
#print axioms MMN.stateBudget_le_polynomial
#print axioms MMN.MatchingOracleCorrect
#print axioms MMN.MatchingOracleFamilyCorrect
#print axioms MMN.constructOriginal
#print axioms MMN.constructTranslated
#print axioms MMN.constructOriginal_spec
#print axioms MMN.constructTranslated_spec
#print axioms MMN.constructOriginal_parameter_queries
#print axioms MMN.constructTranslated_parameter_queries
#print axioms MMN.constructOriginal_exponential_queries
#print axioms MMN.initializationBudget
#print axioms MMN.roundBudget
#print axioms MMN.roundBudget_le
#print axioms MMN.constructionBudget
#print axioms MMN.queryBudget_le
#print axioms MMN.constructionBudget_cubic_coefficient
#print axioms MMN.constructTranslated_cubic_queries
#print axioms MMN.reduceNormalized
#print axioms MMN.reduceNormalized_spec
#print axioms MMN.feasible_card_le_of_one_edge
#print axioms MMN.saturateGraph_spec_bounded
#print axioms MMN.reduceLarge_spec

/-! ## Randomized construction -/

#print axioms MMN.RandomizedQuartic.ExplicitRandomized
#print axioms MMN.RandomizedQuartic.Good
#print axioms MMN.RandomizedQuartic.bitTape_cardinality
#print axioms MMN.RandomizedQuartic.constructionBits
#print axioms MMN.RandomizedQuartic.constructionBits_polynomial
#print axioms MMN.RandomizedQuartic.badBitTapes
#print axioms MMN.RandomizedQuartic.badBitTapes_bound
#print axioms MMN.RandomizedQuartic.mem_badBitTapes
#print axioms MMN.RandomizedQuartic.mem_explicitBadTapes
#print axioms MMN.RandomizedQuartic.explicitBadTapes_eq_filter
#print axioms MMN.construct_randomized
#print axioms MMN.RandomizedQuartic.RandomizedEndpoint
#print axioms MMN.RandomizedQuartic.RandomizedMachineRealization
#print axioms MMN.RandomizedQuartic.RandomizedSemantics
#print axioms MMN.RandomizedQuartic.randomized_semantics
#print axioms MMN.RandomizedQuartic.RandomizedMachine.randomizedEndpoint
#print axioms MMN.RandomizedQuartic.RandomizedMachine.randomizedMachineRealization
#print axioms MMN.RandomizedQuartic.constructRandomized_correct
#print axioms MMN.RandomizedQuartic.RandomizedRestoration.randomizedEndpoint_of_two_stages
#print axioms MMN.RandomizedQuartic.cutResponse_preserves_relations
#print axioms MMN.uniform_repair_count

/-! ## Expanded statements -/

#print MMN.MMNStatement
#print MMN.QuadraticLowerBound
#print MMN.MatchingOracleFamilyCorrect
#print MMN.RandomizedQuartic.DeterministicMachineBounds.SingleExponentialMachineRealization
#print MMN.RandomizedQuartic.DeterministicMachineBounds.ParameterSensitiveMachineRealization
#print MMN.RandomizedQuartic.DeterministicMachineBounds.TranslatedParameterSensitiveMachineRealization
#print MMN.RandomizedQuartic.RandomizedEndpoint
#print MMN.RandomizedQuartic.RandomizedMachineRealization
#print MMN.RandomizedQuartic.RandomizedSemantics
#print MMN.RandomizedQuartic.BitStackTM.TM2OutputsInTimeSpace
