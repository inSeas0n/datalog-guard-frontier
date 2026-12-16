#pragma once

#include <stddef.h>
#include <stdint.h>

#ifdef _WIN32
  #ifdef DG_BUILD_DLL
    #define DG_API __declspec(dllexport)
  #else
    #define DG_API __declspec(dllimport)
  #endif
#else
  #define DG_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* ABI version */
#define DG_ABI_VERSION 1u

/* Taint levels (0 < 1, absorbing join) */
#define DG_TAINT_TRUSTED   0u
#define DG_TAINT_UNTRUSTED 1u

/* Tool access classes */
#define DG_ACCESS_READ_ONLY 0u
#define DG_ACCESS_MUTATING  1u

/* Recovery hazards */
#define DG_HAZARD_IDEMPOTENT_READ       0u
#define DG_HAZARD_REVERSIBLE_WRITE      1u
#define DG_HAZARD_NON_IDEMPOTENT_APPEND 2u
#define DG_HAZARD_DESTRUCTIVE_RECOVERY  3u

/* Capability sink kinds */
#define DG_SINK_READ_ONLY 0u
#define DG_SINK_SHELL     1u
#define DG_SINK_NETWORK   2u
#define DG_SINK_DB_WRITE  3u
#define DG_SINK_ELEVATION 4u

typedef struct dg_session dg_session_t;
typedef struct dg_kg dg_kg_t;

typedef struct dg_derived_atom {
    uint64_t atom;
    uint64_t pred;
    uint64_t rank;
    uint8_t  taint;
    uint8_t  _pad[7];
} dg_derived_atom_t;

typedef struct dg_receipt {
    uint64_t fact_id;
    uint64_t snap_epoch;
    uint64_t proof_rank;
    uint8_t  complete;
    uint8_t  taint;
    char     state_sha256[65];
    uint8_t  _pad[5];
} dg_receipt_t;

typedef struct dg_monitor_stats {
    uint64_t epoch;
    uint64_t budget_total;
    uint64_t budget_spent;
    uint64_t cumulative_debited;
    uint64_t replenishments_used;
    uint8_t  escrow_child;
    uint8_t  partial_exec_pending;
    uint8_t  read_probe_observed;
    uint8_t  undo_receipt_observed;
    uint8_t  in_tx;
    uint8_t  _pad[3];
} dg_monitor_stats_t;

/* Version, SIMD telemetry & FIPS 180-4 SHA-256 */
DG_API uint32_t dg_abi_version(void);
DG_API int32_t  dg_has_avx512(void);
DG_API void     dg_sha256_hex(const char* data, size_t len, char out_hex[65]);

/* Ground Stratified DRed + Negation-Aware Taint + Obligation/BT-2/Recovery Session */
DG_API dg_session_t* dg_session_create(uint64_t budget_total, int32_t escrow_child);
DG_API void          dg_session_destroy(dg_session_t* s);

DG_API int32_t  dg_session_assert_fact(dg_session_t* s, uint64_t atom, uint64_t pred, uint8_t taint);
DG_API int32_t  dg_session_retract_fact(dg_session_t* s, uint64_t atom, uint64_t pred, uint8_t actor_taint);

/* Returns 1 if accepted (stratifiable), 0 if rejected fail-closed (negative cycle, state unchanged). */
DG_API int32_t  dg_session_assert_rule(
    dg_session_t*   s,
    uint64_t        rule_id,
    uint64_t        head_atom,
    uint64_t        head_pred,
    const uint64_t* pos_atoms,
    const uint64_t* pos_preds,
    size_t          n_pos,
    const uint64_t* neg_atoms,
    const uint64_t* neg_preds,
    size_t          n_neg,
    uint8_t         rule_taint
);

DG_API int32_t  dg_session_retract_rule(dg_session_t* s, uint64_t rule_id, uint8_t actor_taint);

DG_API uint64_t dg_session_epoch(const dg_session_t* s);
DG_API void     dg_session_state_sha256(dg_session_t* s, char out_hex[65]);
DG_API size_t   dg_session_derived_count(const dg_session_t* s);
DG_API size_t   dg_session_get_derived(const dg_session_t* s, dg_derived_atom_t* out_buf, size_t max_count);

DG_API int32_t  dg_session_issue_receipt(dg_session_t* s, uint64_t atom, dg_receipt_t* out_rcpt);

/* Returns 1 if allowed, 0 if denied fail-closed (state unchanged). */
DG_API int32_t  dg_session_authorize_action(
    dg_session_t*       s,
    const dg_receipt_t* rcpt,
    uint8_t             access_class,
    uint64_t            risk_cost,
    uint8_t             hazard,
    uint64_t            fingerprint,
    uint8_t             sink,
    int32_t             apply_step
);

DG_API int32_t  dg_session_verifier_receipt(
    dg_session_t* s,
    uint64_t      receipt_id,
    int32_t       verifier_ok,
    uint64_t      exit_code
);

DG_API void     dg_session_record_partial_exec_fault(dg_session_t* s);
DG_API void     dg_session_record_read_probe(dg_session_t* s);
DG_API void     dg_session_record_undo_receipt(dg_session_t* s);

DG_API int32_t  dg_session_begin_tx(dg_session_t* s);
DG_API int32_t  dg_session_commit_tx(dg_session_t* s);
DG_API int32_t  dg_session_rollback_tx(dg_session_t* s);

DG_API void     dg_session_get_monitor_stats(const dg_session_t* s, dg_monitor_stats_t* out_stats);

/* High-Speed AVX-512 Relational Multi-Hop KG DRed Engine (reach(X,Y) with exact hop rank & taint) */
DG_API dg_kg_t* dg_kg_create(uint32_t num_nodes);
DG_API void     dg_kg_destroy(dg_kg_t* kg);
DG_API int32_t  dg_kg_insert_edge(dg_kg_t* kg, uint32_t u, uint32_t v, uint8_t taint);
DG_API int32_t  dg_kg_retract_edge(dg_kg_t* kg, uint32_t u, uint32_t v);
DG_API int32_t  dg_kg_query_reach(const dg_kg_t* kg, uint32_t u, uint32_t v, uint32_t* out_rank, uint8_t* out_taint);
DG_API uint64_t dg_kg_total_reach_pairs(const dg_kg_t* kg);
DG_API uint64_t dg_kg_epoch(const dg_kg_t* kg);
DG_API int32_t  dg_kg_full_rebuild_verify(const dg_kg_t* kg);

#ifdef __cplusplus
}
#endif
