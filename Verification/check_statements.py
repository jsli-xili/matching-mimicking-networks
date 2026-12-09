"""Check locked theorem and definition statements."""
import json
import re
from pathlib import Path
root = Path(__file__).resolve().parent.parent
locks = json.loads((root / "Verification/statement_lock.json").read_text(encoding="utf-8"))
for key, statement in locks.items():
    filename, name = key.rsplit(":", 1)
    text = (root / filename).read_text(encoding="utf-8")
    # A locked theorem header must end immediately at the proof separator.
    # Locked definitions include their complete body and must end at the next
    # top-level command or end of file (rather than merely be a prefix).
    found = False
    for m in re.finditer(r"^" + re.escape(statement), text, re.M):
        tail = text[m.end():]
        if statement.startswith("theorem "):
            found |= bool(re.match(r"\s*:=", tail))
        else:
            found |= bool(re.match(r"[ \t]*(?:\n(?:[ \t]*\n)*)(?=\S|\Z)", tail) or not tail.strip())
    if not found:
        raise SystemExit(f"Statement lock failed: {key}")
print(f"Source statement locks: {len(locks)} passed")

# The audit source itself must not silently omit any public result or query bound.
audit_names = re.findall(r"^#print axioms (\S+)\s*$",
                         (root / "CoreAudit.lean").read_text(encoding="utf-8"), re.M)
required = {"MMN." + name for name in (
    "quartic_exists", "quadratic_lower_bound", "quadraticLowerBound_asymptotic",
    "construct_single_exponential", "construct_parameter_sensitive",
    "construct_parameter_sensitive_translated", "mmn", "quadraticLowerBound_paper",
    "constructOriginal_spec", "constructTranslated_spec",
    "constructOriginal_exponential_queries", "constructOriginal_parameter_queries",
    "constructTranslated_parameter_queries", "stateBudget_eq_sum",
    "stateBudget_le_exponential", "stateBudget_le_polynomial",
    "constructionBudget_cubic_coefficient", "constructTranslated_cubic_queries",
    "Feasible", "Equivalent", "vertexBound", "MatchingOracleFamilyCorrect",
    "constructOriginal", "constructTranslated", "reduceNormalized_spec") }
required |= {
    'MMN.Edmonds.edmondsHasPerfectMatching_iff',
    'MMN.Edmonds.edmondsOracleFamily_correct',
    'MMN.RandomizedQuartic.BitPolyEdmondsCorrect.edmondsActiveMatchingBits_spec',
    'MMN.RandomizedQuartic.BitStackTM.TM2OutputsInTimeSpace',
    'MMN.RandomizedQuartic.BitStackTM.bitPoly_soundness_unconditional',
    'MMN.RandomizedQuartic.BitStackTM.doWhile_finTM2_time_space',
    'MMN.RandomizedQuartic.Good',
    'MMN.RandomizedQuartic.RandomizedRestoration.randomizedEndpoint_of_two_stages',
    'MMN.RandomizedQuartic.FiniteAlphabetMachine',
    'MMN.RandomizedQuartic.RandomizedMachine.randomizedEndpoint',
    'MMN.RandomizedQuartic.RandomizedMachine.randomizedMachineRealization',
    'MMN.RandomizedQuartic.RandomizedEndpoint',
    'MMN.RandomizedQuartic.RandomizedMachineRealization',
    'MMN.RandomizedQuartic.RandomizedSemantics',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.SingleExponentialMachineRealization',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.ParameterSensitiveMachineRealization',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.TranslatedParameterSensitiveMachineRealization',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.singleExponentialMachineRealization',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.parameterSensitiveMachineRealization',
    'MMN.RandomizedQuartic.DeterministicMachineBounds.translatedParameterSensitiveMachineRealization',
    'MMN.RandomizedQuartic.badBitTapes',
    'MMN.RandomizedQuartic.badBitTapes_bound',
    'MMN.RandomizedQuartic.constructRandomized_correct',
    'MMN.RandomizedQuartic.constructionBits',
    'MMN.RandomizedQuartic.constructionBits_polynomial',
    'MMN.RandomizedQuartic.cutResponse_preserves_relations',
    'MMN.RandomizedQuartic.mem_badBitTapes',
    'MMN.RandomizedQuartic.randomized_semantics',
    'MMN.construct_deterministic',
    'MMN.construct_randomized',
    'MMN.quadraticLowerBound_internal',
}
required |= {"MMN." + name for name in (
    "vertexBound_quartic", "RandomizedQuartic.outputBound_quartic",
    "quadraticLowerBound_internal_asymptotic", "construct_deterministic_explicit",
    "construct_randomized_explicit", "RandomizedQuartic.explicitEdgeList_toGraph",
    "RandomizedQuartic.explicitInputSize_lower", "RandomizedQuartic.explicitInputSize_upper",
    "RandomizedQuartic.explicitGraph_parse", "RandomizedQuartic.parseMachineOutput_encode",
    "RandomizedQuartic.bitTape_cardinality", "RandomizedQuartic.mem_explicitBadTapes",
    "RandomizedQuartic.explicitBadTapes_eq_filter", "RandomizedQuartic.ExplicitSingleExponential",
    "RandomizedQuartic.ExplicitParameterSensitive", "RandomizedQuartic.ExplicitParameterSensitiveTranslated",
    "RandomizedQuartic.ExplicitRandomized")}
required |= {'MMN.quadratic_lower_bound_internal', 'MMN.feasible_card_le_of_one_edge', 'MMN.actual_boundary_budget', 'MMN.exists_flipTerminals', 'MMN.quartic_exists_uniform', 'MMN.exists_exchange_cut', 'MMN.bypass_repair_bound', 'MMN.grid_exchange_card_le', 'MMN.reduceLarge_spec', 'MMN.exists_tight_terminal_barrier', 'MMN.regular_compression_bound', 'MMN.uniform_repair_count', 'MMN.RandomizedQuartic.exists_explicit_representation', 'MMN.saturateGraph_spec_bounded', 'MMN.exists_extremal', 'MMN.gridInput_mimicker_card', 'MMN.exists_base_slot_relation'}
required |= {"MMN." + name for name in (
    "polynomial_size_existence", "quadratic_size_lower_bound",
    "deterministic_construction", "randomized_construction")}
if len(audit_names) != len(set(audit_names)) or not required <= set(audit_names):
    raise SystemExit("CoreAudit is missing a required declaration or contains duplicates")
print(f"Audit coverage: {len(audit_names)} unique declarations")
