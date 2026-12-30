From Cyclith.Runtime Require Import Runtime.

(* DesignIndex *)
Print Assumptions indexRows_lookup.
Print Assumptions cacheOptions_find.
Print Assumptions cacheOptions_lookup.
Print Assumptions cached_values.
Print Assumptions typeKey_inj.
Print Assumptions fieldKey_inj.
Print Assumptions functionKey_inj.
Print Assumptions processKey_inj.
Print Assumptions portKey_inj.
Print Assumptions type_lookup_outside.
Print Assumptions shapeOf_outside.
Print Assumptions packedAtb_outside.
Print Assumptions dimension_outside.
Print Assumptions ixShape_eq.
Print Assumptions ixPacked_eq.
Print Assumptions ixDim_eq.
Print Assumptions ixType_eq.
Print Assumptions ixSymbol_eq.
Print Assumptions ixFunction_eq.
Print Assumptions ixField_eq.
Print Assumptions ixProcess_eq.
Print Assumptions ixPort_eq.
Print Assumptions ixInstance_eq.
Print Assumptions idx_comb_eq.
Print Assumptions cacheValues_missing.
Print Assumptions cached_values_default.
Print Assumptions edgeWrittenMap_outside.
Print Assumptions indexedLocalEdges_outside.
Print Assumptions idx_edge_eq.
Print Assumptions idx_edge_rows_eq.
Print Assumptions idx_source_eq.
Print Assumptions ixStorage_eq.
Print Assumptions ixMember_eq.
Print Assumptions ixPin_eq.

(* FastInitial *)
Print Assumptions indexedMaskedInitial_eq.

(* IndexedComb *)
Print Assumptions indexedKnownCountN_eq.
Print Assumptions indexedInformationCheckAt_eq.
Print Assumptions indexedMergeEffects_eq.
Print Assumptions indexedPartialOutputsBound_eq.
Print Assumptions indexedDesignCapacityN_eq.
Print Assumptions indexedRound_eq.

(* IndexedEdge *)
Print Assumptions indexedEffectsDisjoint_eq.
Print Assumptions compileEdgeLocal_eq.
Print Assumptions compileEdgeTree_eq.
Print Assumptions indexedEdgePhase_eq.

(* IndexedCycle *)
Print Assumptions compileExternal_eq.
Print Assumptions indexedMaskedSettle_eq.
Print Assumptions indexedCycleRun_eq.
Print Assumptions indexedMTrs_rep_n_eq.
Print Assumptions indexedMTrs_rep_n_certified.

(* IndexedNative *)
Print Assumptions checkedIndexedMTrs_eq.
