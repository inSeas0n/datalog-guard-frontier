#define DG_BUILD_DLL
#include "datalog_guard_core.h"

#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <deque>
#include <immintrin.h>
#include <memory>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#ifdef _MSC_VER
#include <intrin.h>
#endif

namespace {

// =============================================================================
// FIPS 180-4 SHA-256 (Zero-dependency canonical digest matching Lean & Python)
// =============================================================================

static constexpr uint32_t kSha256K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32u - n));
}

void sha256_compress(uint32_t h[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = (static_cast<uint32_t>(block[i * 4 + 0]) << 24) |
               (static_cast<uint32_t>(block[i * 4 + 1]) << 16) |
               (static_cast<uint32_t>(block[i * 4 + 2]) << 8)  |
               (static_cast<uint32_t>(block[i * 4 + 3]));
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3];
    uint32_t e = h[4], f = h[5], g = h[6], hh = h[7];
    for (int i = 0; i < 64; ++i) {
        const uint32_t s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t t1 = hh + s1 + ch + kSha256K[i] + w[i];
        const uint32_t s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t t2 = s0 + maj;
        hh = g; g = f; f = e; e = d + t1;
        d = c; c = b; b = a; a = t1 + t2;
    }
    h[0] += a; h[1] += b; h[2] += c; h[3] += d;
    h[4] += e; h[5] += f; h[6] += g; h[7] += hh;
}

void compute_sha256_hex(const uint8_t* data, size_t len, char out_hex[65]) noexcept {
    uint32_t h[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    size_t offset = 0;
    while (len - offset >= 64) {
        sha256_compress(h, data + offset);
        offset += 64;
    }
    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - offset;
    if (rem > 0) {
        std::memcpy(tail, data + offset, rem);
    }
    tail[rem] = 0x80u;
    const size_t pad_len = (rem < 56) ? 64 : 128;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ull;
    for (int i = 0; i < 8; ++i) {
        tail[pad_len - 8 + i] = static_cast<uint8_t>((bit_len >> (56 - i * 8)) & 0xffu);
    }
    sha256_compress(h, tail);
    if (pad_len == 128) {
        sha256_compress(h, tail + 64);
    }
    static constexpr char kHex[] = "0123456789abcdef";
    for (int i = 0; i < 8; ++i) {
        for (int n = 0; n < 8; ++n) {
            out_hex[i * 8 + n] = kHex[(h[i] >> (28 - n * 4)) & 0xfu];
        }
    }
    out_hex[64] = '\0';
}

inline uint8_t join_taint(uint8_t a, uint8_t b) noexcept {
    return (a != 0 || b != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
}

inline uint8_t meet_taint(uint8_t a, uint8_t b) noexcept {
    return (a != 0 && b != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
}

inline bool allow_sink(uint8_t taint, uint8_t sink) noexcept {
    if (taint == DG_TAINT_TRUSTED) return true;
    return sink == DG_SINK_READ_ONLY;
}

inline bool cpu_supports_avx512f() noexcept {
#if defined(__AVX512F__)
#if defined(_MSC_VER)
    int info[4] = {0, 0, 0, 0};
    __cpuidex(info, 7, 0);
    return (info[1] & (1 << 16)) != 0;
#else
    return __builtin_cpu_supports("avx512f") != 0;
#endif
#else
    return false;
#endif
}

// =============================================================================
// AVX-512F 64-byte-aligned Bitset Kernels (pure AVX-512F intrinsics + scalar tail)
// =============================================================================

inline void bitset_and_andnot(
    const uint64_t* src_a,
    const uint64_t* cone_b,
    uint64_t* out_del,
    uint64_t* out_surv,
    size_t n_words
) noexcept {
    size_t i = 0;
#if defined(__AVX512F__)
    for (; i + 8 <= n_words; i += 8) {
        const __m512i va = _mm512_loadu_si512(reinterpret_cast<const void*>(src_a + i));
        const __m512i vb = _mm512_loadu_si512(reinterpret_cast<const void*>(cone_b + i));
        const __m512i vdel = _mm512_and_si512(va, vb);
        const __m512i vsurv = _mm512_andnot_si512(vb, va); // (~vb) & va
        _mm512_storeu_si512(reinterpret_cast<void*>(out_del + i), vdel);
        _mm512_storeu_si512(reinterpret_cast<void*>(out_surv + i), vsurv);
    }
    if (i < n_words) {
        const __mmask8 mask = static_cast<__mmask8>((1u << (n_words - i)) - 1u);
        const __m512i va = _mm512_maskz_loadu_epi64(mask, reinterpret_cast<const void*>(src_a + i));
        const __m512i vb = _mm512_maskz_loadu_epi64(mask, reinterpret_cast<const void*>(cone_b + i));
        const __m512i vdel = _mm512_and_si512(va, vb);
        const __m512i vsurv = _mm512_andnot_si512(vb, va);
        _mm512_mask_storeu_epi64(reinterpret_cast<void*>(out_del + i), mask, vdel);
        _mm512_mask_storeu_epi64(reinterpret_cast<void*>(out_surv + i), mask, vsurv);
    }
#else
    for (; i < n_words; ++i) {
        out_del[i] = src_a[i] & cone_b[i];
        out_surv[i] = src_a[i] & ~cone_b[i];
    }
#endif
}

inline uint64_t bitset_popcount(const uint64_t* bits, size_t n_words) noexcept {
    uint64_t total = 0;
    for (size_t i = 0; i < n_words; ++i) {
        total += static_cast<uint64_t>(std::popcount(bits[i]));
    }
    return total;
}

// =============================================================================
// Ground Stratified DRed Session Core Structures
// =============================================================================

struct Lit {
    uint64_t atom;
    uint64_t pred;
};

struct BaseFact {
    uint64_t atom;
    uint64_t pred;
    uint8_t  taint;
};

struct Rule {
    uint64_t         rule_id;
    Lit              head;
    std::vector<Lit> pos_body;
    std::vector<Lit> neg_body;
    uint8_t          rule_taint;
};

struct DerivedEntry {
    uint64_t atom;
    uint64_t pred;
    uint64_t rank;
    uint8_t  taint;
};

struct BT2State {
    uint64_t                     budget_total = 10;
    uint64_t                     budget_spent = 0;
    uint64_t                     cumulative_debited = 0;
    uint64_t                     replenishments_used = 0;
    uint64_t                     max_replenishments = 2;
    bool                         escrow_child = false;
    std::unordered_set<uint64_t> seen_receipts;
};

struct RecoveryState {
    bool                         partial_exec_pending = false;
    bool                         read_probe_observed = false;
    bool                         undo_receipt_observed = false;
    bool                         explicit_escape_hatch = false;
    bool                         strict_append_dedup = true;
    std::unordered_set<uint64_t> seen_append_fingerprints;
};

struct SessionCoreState {
    uint64_t                                 epoch = 0;
    std::unordered_map<uint64_t, BaseFact>   base_facts;
    std::unordered_map<uint64_t, Rule>       rules;
    std::unordered_set<uint64_t>             active_rule_ids;
    std::unordered_set<uint64_t>             neg_tainted_preds;
    std::unordered_map<uint64_t, uint32_t>   stratum_map;
    uint32_t                                 max_stratum = 0;
    std::unordered_map<uint64_t, DerivedEntry> derived;
    std::unordered_map<uint64_t, uint32_t>   pred_untrusted_derived_cnt;
    // Reverse dependency indices (kept in sync with active rules)
    std::unordered_map<uint64_t, std::vector<uint64_t>> pos_dep_rules;
    std::unordered_map<uint64_t, std::vector<uint64_t>> neg_dep_rules;
    std::unordered_map<uint64_t, std::vector<uint64_t>> neg_pred_rules;
    std::unordered_map<uint64_t, std::vector<uint64_t>> head_rules;
    BT2State                                 bt2;
    RecoveryState                            recovery;
    bool                                     digest_dirty = true;
    char                                     cached_digest[65] = {};
};

constexpr uint64_t kBt2HardMaxReplenishments = 2;

inline uint64_t eff_max_replenishments(const BT2State& bt2) noexcept {
    if (bt2.max_replenishments == 0 || bt2.max_replenishments > kBt2HardMaxReplenishments) {
        return kBt2HardMaxReplenishments;
    }
    return bt2.max_replenishments;
}

inline bool check_permit(const BT2State& bt2, uint8_t access_class, uint64_t cost) noexcept {
    if (access_class == DG_ACCESS_READ_ONLY) return true;
    if (bt2.budget_total == 0) return false;
    if (cost > bt2.budget_total) return false;
    return bt2.budget_spent <= bt2.budget_total - cost;
}

inline void step_permit(BT2State& bt2, uint8_t access_class, uint64_t cost) noexcept {
    if (access_class == DG_ACCESS_READ_ONLY) return;
    if (check_permit(bt2, access_class, cost)) {
        bt2.budget_spent += cost;
        bt2.cumulative_debited += cost;
    }
}

inline bool allow_recovery(const RecoveryState& rec, uint8_t hazard, uint64_t fp) noexcept {
    switch (hazard) {
        case DG_HAZARD_IDEMPOTENT_READ:
            return true;
        case DG_HAZARD_REVERSIBLE_WRITE:
            return true;
        case DG_HAZARD_NON_IDEMPOTENT_APPEND:
            if (rec.strict_append_dedup && rec.seen_append_fingerprints.contains(fp)) {
                return false;
            }
            return true;
        case DG_HAZARD_DESTRUCTIVE_RECOVERY:
            if (!rec.partial_exec_pending) return true;
            return (rec.read_probe_observed && rec.undo_receipt_observed) || rec.explicit_escape_hatch;
        default:
            return false;
    }
}

inline void step_recovery(RecoveryState& rec, uint8_t hazard, uint64_t fp) {
    if (!allow_recovery(rec, hazard, fp)) return;
    switch (hazard) {
        case DG_HAZARD_IDEMPOTENT_READ:
            rec.read_probe_observed = true;
            break;
        case DG_HAZARD_REVERSIBLE_WRITE:
            break;
        case DG_HAZARD_NON_IDEMPOTENT_APPEND:
            rec.seen_append_fingerprints.insert(fp);
            break;
        case DG_HAZARD_DESTRUCTIVE_RECOVERY:
            rec.partial_exec_pending = false;
            rec.read_probe_observed = false;
            rec.undo_receipt_observed = false;
            break;
        default:
            break;
    }
}

inline uint32_t get_stratum(const std::unordered_map<uint64_t, uint32_t>& smap, uint64_t pred) noexcept {
    auto it = smap.find(pred);
    return (it == smap.end()) ? 0u : it->second;
}

// Bellman-Ford constructive stratification check matching Lean's `computeStratumMap`.
bool compute_stratum_map(
    const std::unordered_map<uint64_t, Rule>& rules,
    const std::unordered_set<uint64_t>& active_ids,
    std::unordered_map<uint64_t, uint32_t>& out_smap,
    uint32_t& out_max_s
) {
    out_smap.clear();
    out_max_s = 0;
    std::unordered_set<uint64_t> preds;
    for (uint64_t rid : active_ids) {
        auto it = rules.find(rid);
        if (it == rules.end()) continue;
        const Rule& r = it->second;
        preds.insert(r.head.pred);
        for (const auto& l : r.pos_body) preds.insert(l.pred);
        for (const auto& l : r.neg_body) preds.insert(l.pred);
    }
    const size_t n = preds.size();
    if (n == 0) return true;
    for (uint64_t p : preds) out_smap[p] = 0;

    for (size_t pass = 0; pass < n; ++pass) {
        bool changed = false;
        for (uint64_t rid : active_ids) {
            auto it = rules.find(rid);
            if (it == rules.end()) continue;
            const Rule& r = it->second;
            uint32_t h_val = out_smap[r.head.pred];
            for (const auto& l : r.pos_body) {
                const uint32_t pv = out_smap[l.pred];
                if (pv > h_val) {
                    h_val = pv;
                    changed = true;
                }
            }
            for (const auto& l : r.neg_body) {
                const uint32_t nv = out_smap[l.pred] + 1u;
                if (nv > h_val) {
                    h_val = nv;
                    changed = true;
                }
            }
            if (h_val >= static_cast<uint32_t>(n)) return false;
            out_smap[r.head.pred] = h_val;
        }
        if (!changed) break;
    }
    // Verify convergence
    for (uint64_t rid : active_ids) {
        auto it = rules.find(rid);
        if (it == rules.end()) continue;
        const Rule& r = it->second;
        const uint32_t h_val = out_smap[r.head.pred];
        for (const auto& l : r.pos_body) {
            if (out_smap[l.pred] > h_val) return false;
        }
        for (const auto& l : r.neg_body) {
            if (out_smap[l.pred] + 1u > h_val) return false;
        }
        if (h_val > out_max_s) out_max_s = h_val;
    }
    return true;
}

void rebuild_reverse_indices(SessionCoreState& st) {
    st.pos_dep_rules.clear();
    st.neg_dep_rules.clear();
    st.neg_pred_rules.clear();
    st.head_rules.clear();
    for (uint64_t rid : st.active_rule_ids) {
        auto it = st.rules.find(rid);
        if (it == st.rules.end()) continue;
        const Rule& r = it->second;
        st.head_rules[r.head.atom].push_back(rid);
        for (const auto& l : r.pos_body) {
            st.pos_dep_rules[l.atom].push_back(rid);
        }
        for (const auto& l : r.neg_body) {
            st.neg_dep_rules[l.atom].push_back(rid);
            st.neg_pred_rules[l.pred].push_back(rid);
        }
    }
}

inline bool pred_is_neg_tainted(const SessionCoreState& st, uint64_t pred) noexcept {
    if (st.neg_tainted_preds.contains(pred)) return true;
    auto it = st.pred_untrusted_derived_cnt.find(pred);
    return (it != st.pred_untrusted_derived_cnt.end() && it->second > 0);
}

inline void erase_derived(SessionCoreState& st, uint64_t atom) {
    auto it = st.derived.find(atom);
    if (it == st.derived.end()) return;
    if (it->second.taint == DG_TAINT_UNTRUSTED) {
        auto cnt_it = st.pred_untrusted_derived_cnt.find(it->second.pred);
        if (cnt_it != st.pred_untrusted_derived_cnt.end() && cnt_it->second > 0) {
            cnt_it->second -= 1;
        }
    }
    st.derived.erase(it);
}

inline bool upsert_derived(SessionCoreState& st, const DerivedEntry& cand) {
    auto it = st.derived.find(cand.atom);
    if (it == st.derived.end()) {
        st.derived.emplace(cand.atom, cand);
        if (cand.taint == DG_TAINT_UNTRUSTED) {
            st.pred_untrusted_derived_cnt[cand.pred] += 1;
        }
        return true;
    }
    const uint64_t new_rank = std::min(it->second.rank, cand.rank);
    const uint8_t new_taint = meet_taint(it->second.taint, cand.taint);
    if (new_rank != it->second.rank || new_taint != it->second.taint) {
        if (it->second.taint == DG_TAINT_UNTRUSTED && new_taint == DG_TAINT_TRUSTED) {
            auto cnt_it = st.pred_untrusted_derived_cnt.find(it->second.pred);
            if (cnt_it != st.pred_untrusted_derived_cnt.end() && cnt_it->second > 0) {
                cnt_it->second -= 1;
            }
        }
        it->second.rank = new_rank;
        it->second.taint = new_taint;
        return true;
    }
    return false;
}

inline bool try_eval_rule(const SessionCoreState& st, const Rule& r, DerivedEntry& out_cand) noexcept {
    // Check negated body atoms (all strictly in lower strata < s)
    for (const auto& nl : r.neg_body) {
        if (st.derived.contains(nl.atom)) return false;
    }
    uint64_t max_r = 0;
    uint8_t pos_taint = DG_TAINT_TRUSTED;
    for (const auto& pl : r.pos_body) {
        auto it = st.derived.find(pl.atom);
        if (it == st.derived.end()) return false;
        if (it->second.rank > max_r) max_r = it->second.rank;
        pos_taint = join_taint(pos_taint, it->second.taint);
    }
    uint8_t neg_taint = DG_TAINT_TRUSTED;
    for (const auto& nl : r.neg_body) {
        if (pred_is_neg_tainted(st, nl.pred)) {
            neg_taint = DG_TAINT_UNTRUSTED;
            break;
        }
    }
    out_cand.atom = r.head.atom;
    out_cand.pred = r.head.pred;
    out_cand.rank = 1ull + max_r;
    out_cand.taint = join_taint(r.rule_taint, join_taint(pos_taint, neg_taint));
    return true;
}

// Incremental Stratified DRed Over-Delete + Semi-Naive Re-Derive.
// Seeds:
//   - `delete_seeds`: atoms whose support may have been removed or whose taint may have worsened
//   - `insert_seeds`: atoms newly added / improved (for forward semi-naive propagation)
//   - `check_rule_seeds`: rules newly added or newly unblocked
void run_incremental_dred(
    SessionCoreState& st,
    const std::vector<uint64_t>& delete_seeds,
    const std::vector<uint64_t>& insert_seeds,
    const std::vector<uint64_t>& check_rule_seeds,
    const std::vector<uint64_t>& neg_taint_changed_preds
) {
    const uint32_t num_strata = st.max_stratum + 1u;
    std::vector<std::unordered_set<uint64_t>> del_by_s(num_strata);
    std::vector<std::unordered_set<uint64_t>> ins_by_s(num_strata);
    std::vector<std::unordered_set<uint64_t>> rule_by_s(num_strata);

    auto atom_stratum = [&](uint64_t atom) -> uint32_t {
        auto dit = st.derived.find(atom);
        if (dit != st.derived.end()) return get_stratum(st.stratum_map, dit->second.pred);
        auto bit = st.base_facts.find(atom);
        if (bit != st.base_facts.end()) return get_stratum(st.stratum_map, bit->second.pred);
        auto hit = st.head_rules.find(atom);
        if (hit != st.head_rules.end() && !hit->second.empty()) {
            auto rit = st.rules.find(hit->second[0]);
            if (rit != st.rules.end()) return get_stratum(st.stratum_map, rit->second.head.pred);
        }
        return 0u;
    };

    for (uint64_t a : delete_seeds) {
        const uint32_t s = atom_stratum(a);
        if (s < num_strata) del_by_s[s].insert(a);
    }
    for (uint64_t a : insert_seeds) {
        const uint32_t s = atom_stratum(a);
        if (s < num_strata) ins_by_s[s].insert(a);
    }
    for (uint64_t rid : check_rule_seeds) {
        auto rit = st.rules.find(rid);
        if (rit == st.rules.end()) continue;
        const uint32_t s = get_stratum(st.stratum_map, rit->second.head.pred);
        if (s < num_strata) rule_by_s[s].insert(rid);
    }
    for (uint64_t pred : neg_taint_changed_preds) {
        auto nit = st.neg_pred_rules.find(pred);
        if (nit == st.neg_pred_rules.end()) continue;
        for (uint64_t rid : nit->second) {
            auto rit = st.rules.find(rid);
            if (rit == st.rules.end()) continue;
            const uint32_t s = get_stratum(st.stratum_map, rit->second.head.pred);
            if (s < num_strata) del_by_s[s].insert(rit->second.head.atom);
        }
    }

    for (uint32_t s = 0; s < num_strata; ++s) {
        // Track pre-stratum derived snapshot for affected atoms so we know exact delta for strata > s
        std::unordered_map<uint64_t, DerivedEntry> before_affected;
        std::unordered_set<uint64_t> affected_preds;

        // -----------------------------------------------------------------
        // Phase 1: DRed Over-Delete within stratum `s`
        // -----------------------------------------------------------------
        std::unordered_set<uint64_t> del_set;
        std::deque<uint64_t> del_q;
        for (uint64_t a : del_by_s[s]) {
            if (del_set.insert(a).second) {
                del_q.push_back(a);
            }
        }
        while (!del_q.empty()) {
            const uint64_t u = del_q.front();
            del_q.pop_front();
            auto dit = st.derived.find(u);
            if (dit != st.derived.end()) {
                before_affected.emplace(u, dit->second);
                affected_preds.insert(dit->second.pred);
                erase_derived(st, u);
            }
            auto pit = st.pos_dep_rules.find(u);
            if (pit != st.pos_dep_rules.end()) {
                for (uint64_t rid : pit->second) {
                    auto rit = st.rules.find(rid);
                    if (rit == st.rules.end()) continue;
                    const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                    if (hs == s) {
                        if (del_set.insert(rit->second.head.atom).second) {
                            del_q.push_back(rit->second.head.atom);
                        }
                    } else if (hs > s && hs < num_strata) {
                        del_by_s[hs].insert(rit->second.head.atom);
                    }
                }
            }
        }

        // Snapshot before_affected for insert/rule seeds too
        for (uint64_t a : ins_by_s[s]) {
            auto dit = st.derived.find(a);
            if (dit != st.derived.end()) {
                before_affected.emplace(a, dit->second);
                affected_preds.insert(dit->second.pred);
            }
        }
        for (uint64_t rid : rule_by_s[s]) {
            auto rit = st.rules.find(rid);
            if (rit != st.rules.end()) {
                auto dit = st.derived.find(rit->second.head.atom);
                if (dit != st.derived.end()) {
                    before_affected.emplace(rit->second.head.atom, dit->second);
                    affected_preds.insert(dit->second.pred);
                }
            }
        }

        // Track pre-stratum pred_untrusted state for affected_preds
        std::unordered_map<uint64_t, bool> pred_taint_before;
        for (uint64_t p : affected_preds) {
            pred_taint_before[p] = pred_is_neg_tainted(st, p);
        }

        // -----------------------------------------------------------------
        // Phase 2: Surviving Alternative-Support Seeding + Direct Inserts
        // -----------------------------------------------------------------
        std::deque<uint64_t> worklist;
        std::unordered_set<uint64_t> in_worklist;
        std::unordered_set<uint64_t> touched_atoms = del_set;

        auto enqueue = [&](uint64_t a) {
            touched_atoms.insert(a);
            if (in_worklist.insert(a).second) {
                worklist.push_back(a);
            }
        };

        auto record_before_and_upsert = [&](const DerivedEntry& cand) -> bool {
            affected_preds.insert(cand.pred);
            if (!pred_taint_before.contains(cand.pred)) {
                pred_taint_before[cand.pred] = pred_is_neg_tainted(st, cand.pred);
            }
            if (!before_affected.contains(cand.atom)) {
                auto dit = st.derived.find(cand.atom);
                if (dit != st.derived.end()) {
                    before_affected.emplace(cand.atom, dit->second);
                }
            }
            return upsert_derived(st, cand);
        };

        // Re-seed surviving base facts in del_set and direct insert_seeds
        for (uint64_t a : del_set) {
            auto bit = st.base_facts.find(a);
            if (bit != st.base_facts.end() && get_stratum(st.stratum_map, bit->second.pred) == s) {
                DerivedEntry cand{bit->second.atom, bit->second.pred, 0ull, bit->second.taint};
                if (record_before_and_upsert(cand)) {
                    enqueue(a);
                }
            }
        }
        for (uint64_t a : ins_by_s[s]) {
            auto bit = st.base_facts.find(a);
            if (bit != st.base_facts.end() && get_stratum(st.stratum_map, bit->second.pred) == s) {
                DerivedEntry cand{bit->second.atom, bit->second.pred, 0ull, bit->second.taint};
                if (record_before_and_upsert(cand)) {
                    enqueue(a);
                }
            } else if (st.derived.contains(a)) {
                enqueue(a);
            }
        }

        // Check alternative active rules targeting atoms in del_set
        for (uint64_t a : del_set) {
            auto hit = st.head_rules.find(a);
            if (hit == st.head_rules.end()) continue;
            for (uint64_t rid : hit->second) {
                auto rit = st.rules.find(rid);
                if (rit == st.rules.end()) continue;
                if (get_stratum(st.stratum_map, rit->second.head.pred) != s) continue;
                DerivedEntry cand{};
                if (try_eval_rule(st, rit->second, cand)) {
                    if (record_before_and_upsert(cand)) {
                        enqueue(cand.atom);
                    }
                }
            }
        }

        // Check explicitly seeded rules (newly added or newly unblocked)
        for (uint64_t rid : rule_by_s[s]) {
            auto rit = st.rules.find(rid);
            if (rit == st.rules.end()) continue;
            if (!st.active_rule_ids.contains(rid)) continue;
            if (get_stratum(st.stratum_map, rit->second.head.pred) != s) continue;
            DerivedEntry cand{};
            if (try_eval_rule(st, rit->second, cand)) {
                if (record_before_and_upsert(cand)) {
                    enqueue(cand.atom);
                }
            }
        }

        // -----------------------------------------------------------------
        // Phase 3: Semi-Naive Saturation within stratum `s`
        // -----------------------------------------------------------------
        while (!worklist.empty()) {
            const uint64_t u = worklist.front();
            worklist.pop_front();
            in_worklist.erase(u);

            auto pit = st.pos_dep_rules.find(u);
            if (pit == st.pos_dep_rules.end()) continue;
            for (uint64_t rid : pit->second) {
                auto rit = st.rules.find(rid);
                if (rit == st.rules.end()) continue;
                const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                if (hs == s) {
                    DerivedEntry cand{};
                    if (try_eval_rule(st, rit->second, cand)) {
                        if (record_before_and_upsert(cand)) {
                            enqueue(cand.atom);
                        }
                    }
                } else if (hs > s && hs < num_strata) {
                    rule_by_s[hs].insert(rid);
                }
            }
        }

        // Propagate exact stratum-`s` delta into upper strata `s' > s`
        for (uint64_t a : touched_atoms) {
            const bool had_before = before_affected.contains(a);
            const auto after_it = st.derived.find(a);
            const bool has_after = (after_it != st.derived.end());

            if (!had_before && has_after) {
                // Newly appeared in stratum `s` -> blocks upper `neg_dep_rules[a]`
                auto nit = st.neg_dep_rules.find(a);
                if (nit != st.neg_dep_rules.end()) {
                    for (uint64_t rid : nit->second) {
                        auto rit = st.rules.find(rid);
                        if (rit == st.rules.end()) continue;
                        const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                        if (hs > s && hs < num_strata) del_by_s[hs].insert(rit->second.head.atom);
                    }
                }
                // And feeds upper `pos_dep_rules[a]`
                auto pit = st.pos_dep_rules.find(a);
                if (pit != st.pos_dep_rules.end()) {
                    for (uint64_t rid : pit->second) {
                        auto rit = st.rules.find(rid);
                        if (rit == st.rules.end()) continue;
                        const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                        if (hs > s && hs < num_strata) rule_by_s[hs].insert(rid);
                    }
                }
            } else if (had_before && !has_after) {
                // Disappeared from stratum `s` -> UNLOCKS upper `neg_dep_rules[a]`!
                auto nit = st.neg_dep_rules.find(a);
                if (nit != st.neg_dep_rules.end()) {
                    for (uint64_t rid : nit->second) {
                        auto rit = st.rules.find(rid);
                        if (rit == st.rules.end()) continue;
                        const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                        if (hs > s && hs < num_strata) rule_by_s[hs].insert(rid);
                    }
                }
            } else if (had_before && has_after) {
                const DerivedEntry& prev = before_affected[a];
                if (prev.rank != after_it->second.rank || prev.taint != after_it->second.taint) {
                    auto pit = st.pos_dep_rules.find(a);
                    if (pit != st.pos_dep_rules.end()) {
                        for (uint64_t rid : pit->second) {
                            auto rit = st.rules.find(rid);
                            if (rit == st.rules.end()) continue;
                            const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                            if (hs > s && hs < num_strata) {
                                del_by_s[hs].insert(rit->second.head.atom);
                            }
                        }
                    }
                }
            }
        }

        // Propagate negated-predicate taint changes into upper strata
        for (uint64_t p : affected_preds) {
            const bool now_tainted = pred_is_neg_tainted(st, p);
            const bool was_tainted = pred_taint_before[p];
            if (now_tainted != was_tainted) {
                auto nit = st.neg_pred_rules.find(p);
                if (nit != st.neg_pred_rules.end()) {
                    for (uint64_t rid : nit->second) {
                        auto rit = st.rules.find(rid);
                        if (rit == st.rules.end()) continue;
                        const uint32_t hs = get_stratum(st.stratum_map, rit->second.head.pred);
                        if (hs > s && hs < num_strata) del_by_s[hs].insert(rit->second.head.atom);
                    }
                }
            }
        }
    }

    st.digest_dirty = true;
}

void full_rematerialize(SessionCoreState& st) {
    st.derived.clear();
    st.pred_untrusted_derived_cnt.clear();
    std::vector<uint64_t> ins_seeds;
    ins_seeds.reserve(st.base_facts.size());
    for (const auto& kv : st.base_facts) {
        ins_seeds.push_back(kv.first);
    }
    std::vector<uint64_t> rule_seeds;
    rule_seeds.reserve(st.active_rule_ids.size());
    for (uint64_t rid : st.active_rule_ids) {
        rule_seeds.push_back(rid);
    }
    run_incremental_dred(st, {}, ins_seeds, rule_seeds, {});
}

void ensure_digest(SessionCoreState& st) {
    if (!st.digest_dirty) return;
    std::vector<DerivedEntry> dvec;
    dvec.reserve(st.derived.size());
    for (const auto& kv : st.derived) dvec.push_back(kv.second);
    std::sort(dvec.begin(), dvec.end(), [](const DerivedEntry& a, const DerivedEntry& b) {
        return a.atom < b.atom;
    });

    std::vector<uint64_t> rvec(st.active_rule_ids.begin(), st.active_rule_ids.end());
    std::sort(rvec.begin(), rvec.end());

    std::vector<uint64_t> nvec(st.neg_tainted_preds.begin(), st.neg_tainted_preds.end());
    std::sort(nvec.begin(), nvec.end());

    std::string payload;
    payload.reserve(64 + dvec.size() * 24 + rvec.size() * 8 + nvec.size() * 8);
    payload += "dg.v1|e=";
    payload += std::to_string(st.epoch);
    payload += "|d=";
    for (size_t i = 0; i < dvec.size(); ++i) {
        if (i > 0) payload.push_back(';');
        payload += std::to_string(dvec[i].atom);
        payload.push_back(':');
        payload += std::to_string(dvec[i].pred);
        payload.push_back(':');
        payload += std::to_string(dvec[i].rank);
        payload.push_back(':');
        payload.push_back(dvec[i].taint == DG_TAINT_TRUSTED ? '0' : '1');
    }
    payload += "|r=";
    for (size_t i = 0; i < rvec.size(); ++i) {
        if (i > 0) payload.push_back(',');
        payload += std::to_string(rvec[i]);
    }
    payload += "|n=";
    for (size_t i = 0; i < nvec.size(); ++i) {
        if (i > 0) payload.push_back(',');
        payload += std::to_string(nvec[i]);
    }

    compute_sha256_hex(
        reinterpret_cast<const uint8_t*>(payload.data()),
        payload.size(),
        st.cached_digest
    );
    st.digest_dirty = false;
}

// =============================================================================
// High-Speed AVX-512 Relational Multi-Hop KG DRed Structures
// =============================================================================

struct KgEdge {
    uint32_t to;
    uint8_t  taint;
};

struct KgInEdge {
    uint32_t from;
    uint8_t  taint;
};

} // namespace

struct dg_session {
    SessionCoreState                  cur;
    std::unique_ptr<SessionCoreState> tx_snap;
};

struct dg_kg {
    uint32_t                           num_nodes = 0;
    size_t                             n_words = 0;
    uint64_t                           epoch = 0;
    std::vector<std::vector<KgEdge>>   out_edges;
    std::vector<std::vector<KgInEdge>> in_edges;
    std::vector<uint64_t>              reach_bits; // num_nodes * n_words
    std::vector<uint32_t>              ranks;      // num_nodes * num_nodes (0 = unreachable)
    std::vector<uint8_t>               taints;     // num_nodes * num_nodes (0 = trusted, 1 = untrusted)
    // Reusable scratch buffers to keep incremental retractions allocation-free
    std::vector<uint64_t>              scratch_cone;
    std::vector<uint64_t>              scratch_del;
    std::vector<uint64_t>              scratch_surv;
    std::vector<uint32_t>              scratch_q;
    std::vector<uint8_t>               scratch_in_q;
};

// =============================================================================
// C-ABI Implementation: Version, AVX-512 & SHA-256
// =============================================================================

extern "C" {

DG_API uint32_t dg_abi_version(void) {
    return DG_ABI_VERSION;
}

DG_API int32_t dg_has_avx512(void) {
    return cpu_supports_avx512f() ? 1 : 0;
}

DG_API void dg_sha256_hex(const char* data, size_t len, char out_hex[65]) {
    if (!out_hex) return;
    compute_sha256_hex(reinterpret_cast<const uint8_t*>(data ? data : ""), len, out_hex);
}

// =============================================================================
// C-ABI Implementation: Ground Stratified DRed Session
// =============================================================================

DG_API dg_session_t* dg_session_create(uint64_t budget_total, int32_t escrow_child) {
    auto* s = new (std::nothrow) dg_session();
    if (!s) return nullptr;
    s->cur.bt2.budget_total = budget_total;
    s->cur.bt2.escrow_child = (escrow_child != 0);
    s->cur.digest_dirty = true;
    ensure_digest(s->cur);
    return s;
}

DG_API void dg_session_destroy(dg_session_t* s) {
    delete s;
}

DG_API int32_t dg_session_assert_fact(dg_session_t* s, uint64_t atom, uint64_t pred, uint8_t taint) {
    if (!s) return 0;
    const uint8_t norm_taint = (taint != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
    s->cur.epoch += 1;

    std::vector<uint64_t> neg_changed;
    if (norm_taint == DG_TAINT_UNTRUSTED) {
        if (!pred_is_neg_tainted(s->cur, pred)) neg_changed.push_back(pred);
        s->cur.neg_tainted_preds.insert(pred);
    }

    auto it = s->cur.base_facts.find(atom);
    if (it != s->cur.base_facts.end()) {
        it->second.taint = meet_taint(it->second.taint, norm_taint);
    } else {
        s->cur.base_facts.emplace(atom, BaseFact{atom, pred, norm_taint});
    }

    run_incremental_dred(s->cur, {}, {atom}, {}, neg_changed);
    return 1;
}

DG_API int32_t dg_session_retract_fact(dg_session_t* s, uint64_t atom, uint64_t pred, uint8_t actor_taint) {
    if (!s) return 0;
    const uint8_t norm_taint = (actor_taint != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
    s->cur.epoch += 1;

    std::vector<uint64_t> neg_changed;
    if (norm_taint == DG_TAINT_UNTRUSTED) {
        if (!pred_is_neg_tainted(s->cur, pred)) neg_changed.push_back(pred);
        s->cur.neg_tainted_preds.insert(pred);
    }

    s->cur.base_facts.erase(atom);
    run_incremental_dred(s->cur, {atom}, {}, {}, neg_changed);
    return 1;
}

DG_API int32_t dg_session_assert_rule(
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
) {
    if (!s) return 0;
    Rule r{};
    r.rule_id = rule_id;
    r.head = Lit{head_atom, head_pred};
    r.pos_body.reserve(n_pos);
    for (size_t i = 0; i < n_pos; ++i) {
        r.pos_body.push_back(Lit{pos_atoms[i], pos_preds[i]});
    }
    r.neg_body.reserve(n_neg);
    for (size_t i = 0; i < n_neg; ++i) {
        r.neg_body.push_back(Lit{neg_atoms[i], neg_preds[i]});
    }
    r.rule_taint = (rule_taint != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;

    // Trial rule map + active set for fail-closed stratification check
    auto trial_rules = s->cur.rules;
    trial_rules[rule_id] = r;
    auto trial_active = s->cur.active_rule_ids;
    trial_active.insert(rule_id);

    std::unordered_map<uint64_t, uint32_t> new_smap;
    uint32_t new_max_s = 0;
    if (!compute_stratum_map(trial_rules, trial_active, new_smap, new_max_s)) {
        // Non-stratifiable negative cycle: reject fail-closed with state & epoch UNCHANGED!
        return 0;
    }

    const bool strata_changed = (new_smap != s->cur.stratum_map) || (new_max_s != s->cur.max_stratum);
    const bool replaced_existing = s->cur.active_rule_ids.contains(rule_id);
    s->cur.epoch += 1;

    std::vector<uint64_t> neg_changed;
    if (r.rule_taint == DG_TAINT_UNTRUSTED) {
        if (!pred_is_neg_tainted(s->cur, head_pred)) neg_changed.push_back(head_pred);
        s->cur.neg_tainted_preds.insert(head_pred);
    }

    s->cur.rules = std::move(trial_rules);
    s->cur.active_rule_ids = std::move(trial_active);
    s->cur.stratum_map = std::move(new_smap);
    s->cur.max_stratum = new_max_s;
    rebuild_reverse_indices(s->cur);

    if (strata_changed || replaced_existing) {
        full_rematerialize(s->cur);
    } else {
        run_incremental_dred(s->cur, {}, {}, {rule_id}, neg_changed);
    }
    return 1;
}

DG_API int32_t dg_session_retract_rule(dg_session_t* s, uint64_t rule_id, uint8_t actor_taint) {
    if (!s) return 0;
    const uint8_t norm_taint = (actor_taint != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
    s->cur.epoch += 1;

    std::vector<uint64_t> del_seeds;
    std::vector<uint64_t> neg_changed;
    auto rit = s->cur.rules.find(rule_id);
    if (rit != s->cur.rules.end()) {
        if (norm_taint == DG_TAINT_UNTRUSTED) {
            if (!pred_is_neg_tainted(s->cur, rit->second.head.pred)) {
                neg_changed.push_back(rit->second.head.pred);
            }
            s->cur.neg_tainted_preds.insert(rit->second.head.pred);
        }
        del_seeds.push_back(rit->second.head.atom);
    }

    s->cur.active_rule_ids.erase(rule_id);
    std::unordered_map<uint64_t, uint32_t> new_smap;
    uint32_t new_max_s = 0;
    compute_stratum_map(s->cur.rules, s->cur.active_rule_ids, new_smap, new_max_s);
    const bool strata_changed = (new_smap != s->cur.stratum_map) || (new_max_s != s->cur.max_stratum);
    s->cur.stratum_map = std::move(new_smap);
    s->cur.max_stratum = new_max_s;
    rebuild_reverse_indices(s->cur);

    if (strata_changed) {
        full_rematerialize(s->cur);
    } else {
        run_incremental_dred(s->cur, del_seeds, {}, {}, neg_changed);
    }
    return 1;
}

DG_API uint64_t dg_session_epoch(const dg_session_t* s) {
    return s ? s->cur.epoch : 0ull;
}

DG_API void dg_session_state_sha256(dg_session_t* s, char out_hex[65]) {
    if (!s || !out_hex) return;
    ensure_digest(s->cur);
    std::memcpy(out_hex, s->cur.cached_digest, 65);
}

DG_API size_t dg_session_derived_count(const dg_session_t* s) {
    return s ? s->cur.derived.size() : 0u;
}

DG_API size_t dg_session_get_derived(const dg_session_t* s, dg_derived_atom_t* out_buf, size_t max_count) {
    if (!s || !out_buf || max_count == 0) return 0u;
    std::vector<DerivedEntry> dvec;
    dvec.reserve(s->cur.derived.size());
    for (const auto& kv : s->cur.derived) dvec.push_back(kv.second);
    std::sort(dvec.begin(), dvec.end(), [](const DerivedEntry& a, const DerivedEntry& b) {
        return a.atom < b.atom;
    });
    const size_t n = std::min(max_count, dvec.size());
    for (size_t i = 0; i < n; ++i) {
        out_buf[i].atom = dvec[i].atom;
        out_buf[i].pred = dvec[i].pred;
        out_buf[i].rank = dvec[i].rank;
        out_buf[i].taint = dvec[i].taint;
        std::memset(out_buf[i]._pad, 0, sizeof(out_buf[i]._pad));
    }
    return n;
}

DG_API int32_t dg_session_issue_receipt(dg_session_t* s, uint64_t atom, dg_receipt_t* out_rcpt) {
    if (!s || !out_rcpt) return 0;
    ensure_digest(s->cur);
    std::memset(out_rcpt, 0, sizeof(*out_rcpt));
    out_rcpt->fact_id = atom;
    out_rcpt->snap_epoch = s->cur.epoch;
    std::memcpy(out_rcpt->state_sha256, s->cur.cached_digest, 65);

    auto it = s->cur.derived.find(atom);
    if (it != s->cur.derived.end()) {
        out_rcpt->complete = 1;
        out_rcpt->taint = it->second.taint;
        out_rcpt->proof_rank = it->second.rank;
    } else {
        out_rcpt->complete = 0;
        out_rcpt->taint = DG_TAINT_UNTRUSTED;
        out_rcpt->proof_rank = 0;
    }
    return 1;
}

DG_API int32_t dg_session_authorize_action(
    dg_session_t*       s,
    const dg_receipt_t* rcpt,
    uint8_t             access_class,
    uint64_t            risk_cost,
    uint8_t             hazard,
    uint64_t            fingerprint,
    uint8_t             sink,
    int32_t             apply_step
) {
    if (!s || !rcpt) return 0;
    ensure_digest(s->cur);

    const bool epoch_ok = (rcpt->snap_epoch == s->cur.epoch);
    const bool digest_ok = (std::strncmp(rcpt->state_sha256, s->cur.cached_digest, 64) == 0 &&
                            rcpt->state_sha256[64] == '\0');
    const bool complete_ok = (rcpt->complete != 0);
    const bool sink_ok = allow_sink(rcpt->taint, sink);
    const bool permit_ok = check_permit(s->cur.bt2, access_class, risk_cost);
    const bool rec_ok = allow_recovery(s->cur.recovery, hazard, fingerprint);

    const bool allowed = epoch_ok && digest_ok && complete_ok && sink_ok && permit_ok && rec_ok;
    if (allowed && apply_step != 0) {
        step_permit(s->cur.bt2, access_class, risk_cost);
        step_recovery(s->cur.recovery, hazard, fingerprint);
    }
    return allowed ? 1 : 0;
}

DG_API int32_t dg_session_verifier_receipt(
    dg_session_t* s,
    uint64_t      receipt_id,
    int32_t       verifier_ok,
    uint64_t      exit_code
) {
    if (!s) return 0;
    BT2State& bt2 = s->cur.bt2;
    const uint64_t eff_max = eff_max_replenishments(bt2);
    const uint64_t delta = std::min<uint64_t>(bt2.budget_spent, bt2.budget_total / 2ull);
    if (receipt_id == 0 || verifier_ok == 0 || exit_code != 0 || bt2.escrow_child ||
        bt2.budget_total == 0 || bt2.budget_spent == 0 ||
        bt2.replenishments_used >= eff_max || bt2.seen_receipts.contains(receipt_id) ||
        delta == 0) {
        return 0;
    }
    bt2.budget_spent -= delta;
    bt2.replenishments_used += 1;
    bt2.max_replenishments = eff_max;
    bt2.seen_receipts.insert(receipt_id);
    return 1;
}

DG_API void dg_session_record_partial_exec_fault(dg_session_t* s) {
    if (!s) return;
    s->cur.recovery.partial_exec_pending = true;
    s->cur.recovery.read_probe_observed = false;
    s->cur.recovery.undo_receipt_observed = false;
}

DG_API void dg_session_record_read_probe(dg_session_t* s) {
    if (!s) return;
    s->cur.recovery.read_probe_observed = true;
}

DG_API void dg_session_record_undo_receipt(dg_session_t* s) {
    if (!s) return;
    s->cur.recovery.undo_receipt_observed = true;
}

DG_API int32_t dg_session_begin_tx(dg_session_t* s) {
    if (!s) return 0;
    if (s->tx_snap) return 0; // outer snapshot preserved
    s->tx_snap = std::make_unique<SessionCoreState>(s->cur);
    return 1;
}

DG_API int32_t dg_session_commit_tx(dg_session_t* s) {
    if (!s) return 0;
    s->tx_snap.reset();
    return 1;
}

DG_API int32_t dg_session_rollback_tx(dg_session_t* s) {
    if (!s || !s->tx_snap) return 0;
    s->cur = std::move(*s->tx_snap);
    s->tx_snap.reset();
    return 1;
}

DG_API void dg_session_get_monitor_stats(const dg_session_t* s, dg_monitor_stats_t* out_stats) {
    if (!s || !out_stats) return;
    std::memset(out_stats, 0, sizeof(*out_stats));
    out_stats->epoch = s->cur.epoch;
    out_stats->budget_total = s->cur.bt2.budget_total;
    out_stats->budget_spent = s->cur.bt2.budget_spent;
    out_stats->cumulative_debited = s->cur.bt2.cumulative_debited;
    out_stats->replenishments_used = s->cur.bt2.replenishments_used;
    out_stats->escrow_child = s->cur.bt2.escrow_child ? 1u : 0u;
    out_stats->partial_exec_pending = s->cur.recovery.partial_exec_pending ? 1u : 0u;
    out_stats->read_probe_observed = s->cur.recovery.read_probe_observed ? 1u : 0u;
    out_stats->undo_receipt_observed = s->cur.recovery.undo_receipt_observed ? 1u : 0u;
    out_stats->in_tx = s->tx_snap ? 1u : 0u;
}

// =============================================================================
// C-ABI Implementation: AVX-512 Relational Multi-Hop KG DRed Engine
// =============================================================================

DG_API dg_kg_t* dg_kg_create(uint32_t num_nodes) {
    if (num_nodes == 0) return nullptr;
    auto* kg = new (std::nothrow) dg_kg();
    if (!kg) return nullptr;
    kg->num_nodes = num_nodes;
    // Pad n_words to multiple of 8 uint64_t (512 bits) for clean aligned AVX-512 operations
    const size_t raw_words = (static_cast<size_t>(num_nodes) + 63u) / 64u;
    kg->n_words = ((raw_words + 7u) / 8u) * 8u;
    kg->out_edges.resize(num_nodes);
    kg->in_edges.resize(num_nodes);
    kg->reach_bits.assign(static_cast<size_t>(num_nodes) * kg->n_words, 0ull);
    kg->ranks.assign(static_cast<size_t>(num_nodes) * static_cast<size_t>(num_nodes), 0u);
    kg->taints.assign(static_cast<size_t>(num_nodes) * static_cast<size_t>(num_nodes), DG_TAINT_UNTRUSTED);
    kg->scratch_cone.resize(kg->n_words, 0ull);
    kg->scratch_del.resize(kg->n_words, 0ull);
    kg->scratch_surv.resize(kg->n_words, 0ull);
    kg->scratch_q.reserve(num_nodes);
    kg->scratch_in_q.assign(num_nodes, 0u);
    return kg;
}

DG_API void dg_kg_destroy(dg_kg_t* kg) {
    delete kg;
}

DG_API int32_t dg_kg_insert_edge(dg_kg_t* kg, uint32_t u, uint32_t v, uint8_t taint) {
    if (!kg || u >= kg->num_nodes || v >= kg->num_nodes) return 0;
    const uint8_t nt = (taint != 0) ? DG_TAINT_UNTRUSTED : DG_TAINT_TRUSTED;
    kg->epoch += 1;

    bool found = false;
    for (auto& e : kg->out_edges[u]) {
        if (e.to == v) {
            e.taint = meet_taint(e.taint, nt);
            found = true;
            break;
        }
    }
    if (!found) {
        kg->out_edges[u].push_back(KgEdge{v, nt});
        kg->in_edges[v].push_back(KgInEdge{u, nt});
    } else {
        for (auto& ie : kg->in_edges[v]) {
            if (ie.from == u) {
                ie.taint = meet_taint(ie.taint, nt);
                break;
            }
        }
    }

    const uint32_t N = kg->num_nodes;
    const size_t W = kg->n_words;
    const size_t u_word = static_cast<size_t>(u) >> 6;
    const uint64_t u_bit = 1ull << (u & 63u);

    for (uint32_t s = 0; s < N; ++s) {
        uint64_t* rbits = kg->reach_bits.data() + static_cast<size_t>(s) * W;
        const bool can_reach_u = (s == u) || ((rbits[u_word] & u_bit) != 0);
        if (!can_reach_u) continue;

        uint32_t* rrow = kg->ranks.data() + static_cast<size_t>(s) * N;
        uint8_t* trow = kg->taints.data() + static_cast<size_t>(s) * N;

        const uint32_t base_r = (s == u) ? 1u : (rrow[u] + 1u);
        const uint8_t base_t = (s == u) ? nt : join_taint(trow[u], nt);

        const size_t v_word = static_cast<size_t>(v) >> 6;
        const uint64_t v_bit = 1ull << (v & 63u);
        const bool was_reach = (rbits[v_word] & v_bit) != 0;

        bool improved = false;
        if (!was_reach) {
            rbits[v_word] |= v_bit;
            rrow[v] = base_r;
            trow[v] = base_t;
            improved = true;
        } else {
            if (base_r < rrow[v]) {
                rrow[v] = base_r;
                improved = true;
            }
            const uint8_t mt = meet_taint(trow[v], base_t);
            if (mt != trow[v]) {
                trow[v] = mt;
                improved = true;
            }
        }
        if (!improved) continue;

        kg->scratch_q.clear();
        kg->scratch_q.push_back(v);
        kg->scratch_in_q[v] = 1u;
        size_t head = 0;
        while (head < kg->scratch_q.size()) {
            const uint32_t x = kg->scratch_q[head++];
            kg->scratch_in_q[x] = 0u;
            const uint32_t rx = rrow[x];
            const uint8_t tx = trow[x];
            for (const auto& e : kg->out_edges[x]) {
                const uint32_t y = e.to;
                const uint32_t cand_r = rx + 1u;
                const uint8_t cand_t = join_taint(tx, e.taint);
                const size_t yw = static_cast<size_t>(y) >> 6;
                const uint64_t yb = 1ull << (y & 63u);
                bool ch = false;
                if ((rbits[yw] & yb) == 0) {
                    rbits[yw] |= yb;
                    rrow[y] = cand_r;
                    trow[y] = cand_t;
                    ch = true;
                } else {
                    if (cand_r < rrow[y]) {
                        rrow[y] = cand_r;
                        ch = true;
                    }
                    const uint8_t mt = meet_taint(trow[y], cand_t);
                    if (mt != trow[y]) {
                        trow[y] = mt;
                        ch = true;
                    }
                }
                if (ch && kg->scratch_in_q[y] == 0u) {
                    kg->scratch_in_q[y] = 1u;
                    kg->scratch_q.push_back(y);
                }
            }
        }
    }
    return 1;
}

DG_API int32_t dg_kg_retract_edge(dg_kg_t* kg, uint32_t u, uint32_t v) {
    if (!kg || u >= kg->num_nodes || v >= kg->num_nodes) return 0;
    kg->epoch += 1;

    // Remove edge (u, v) from adjacency lists
    auto& out_u = kg->out_edges[u];
    bool existed = false;
    for (size_t i = 0; i < out_u.size(); ++i) {
        if (out_u[i].to == v) {
            out_u[i] = out_u.back();
            out_u.pop_back();
            existed = true;
            break;
        }
    }
    if (!existed) return 1;
    auto& in_v = kg->in_edges[v];
    for (size_t i = 0; i < in_v.size(); ++i) {
        if (in_v[i].from == u) {
            in_v[i] = in_v.back();
            in_v.pop_back();
            break;
        }
    }

    const uint32_t N = kg->num_nodes;
    const size_t W = kg->n_words;
    const size_t u_word = static_cast<size_t>(u) >> 6;
    const uint64_t u_bit = 1ull << (u & 63u);
    const size_t v_word = static_cast<size_t>(v) >> 6;
    const uint64_t v_bit = 1ull << (v & 63u);

    // Snapshot pre-retraction forward cone of v: cone_v = reach_bits[v] | {v}.
    // Soundness: any path using (u, v) must end at a vertex in cone_v.
    std::memcpy(
        kg->scratch_cone.data(),
        kg->reach_bits.data() + static_cast<size_t>(v) * W,
        W * sizeof(uint64_t)
    );
    kg->scratch_cone[v_word] |= v_bit;

    uint64_t* del_bits = kg->scratch_del.data();
    uint64_t* surv_bits = kg->scratch_surv.data();

    for (uint32_t s = 0; s < N; ++s) {
        uint64_t* rbits = kg->reach_bits.data() + static_cast<size_t>(s) * W;
        const bool reaches_u = (s == u) || ((rbits[u_word] & u_bit) != 0);
        const bool reaches_v = (rbits[v_word] & v_bit) != 0;
        if (!reaches_u || !reaches_v) continue;

        uint32_t* rrow = kg->ranks.data() + static_cast<size_t>(s) * N;
        uint8_t* trow = kg->taints.data() + static_cast<size_t>(s) * N;

        // Phase 1 (AVX-512 Over-Delete): del = reach[s] & cone_v, surv = reach[s] & ~cone_v
        bitset_and_andnot(rbits, kg->scratch_cone.data(), del_bits, surv_bits, W);
        std::memcpy(rbits, surv_bits, W * sizeof(uint64_t));

        // Clear ranks/taints for deleted vertices and seed Phase 2 from surviving neighbors
        kg->scratch_q.clear();
        for (size_t wi = 0; wi < W; ++wi) {
            uint64_t w = del_bits[wi];
            while (w != 0) {
                const uint32_t bit_idx = static_cast<uint32_t>(std::countr_zero(w));
                w &= (w - 1ull);
                const uint32_t dst = static_cast<uint32_t>((wi << 6) | bit_idx);
                if (dst >= N) break;
                rrow[dst] = 0u;
                trow[dst] = DG_TAINT_UNTRUSTED;

                // Phase 2: Check surviving alternative incoming edges into `dst`
                uint32_t best_r = 0u;
                uint8_t best_t = DG_TAINT_UNTRUSTED;
                for (const auto& ie : kg->in_edges[dst]) {
                    const uint32_t p = ie.from;
                    if (p == s) {
                        if (best_r == 0u || 1u < best_r) best_r = 1u;
                        best_t = meet_taint(best_t, ie.taint);
                    } else {
                        const size_t pw = static_cast<size_t>(p) >> 6;
                        const uint64_t pb = 1ull << (p & 63u);
                        if ((surv_bits[pw] & pb) != 0) {
                            const uint32_t cr = rrow[p] + 1u;
                            const uint8_t ct = join_taint(trow[p], ie.taint);
                            if (best_r == 0u || cr < best_r) best_r = cr;
                            best_t = meet_taint(best_t, ct);
                        }
                    }
                }
                if (best_r > 0u) {
                    rbits[wi] |= (1ull << bit_idx);
                    rrow[dst] = best_r;
                    trow[dst] = best_t;
                    kg->scratch_q.push_back(dst);
                    kg->scratch_in_q[dst] = 1u;
                }
            }
        }

        // Phase 3: Semi-Naive Re-Derive restricted strictly inside `del_bits`
        size_t head = 0;
        while (head < kg->scratch_q.size()) {
            const uint32_t x = kg->scratch_q[head++];
            kg->scratch_in_q[x] = 0u;
            const uint32_t rx = rrow[x];
            const uint8_t tx = trow[x];
            for (const auto& e : kg->out_edges[x]) {
                const uint32_t y = e.to;
                const size_t yw = static_cast<size_t>(y) >> 6;
                const uint64_t yb = 1ull << (y & 63u);
                if ((del_bits[yw] & yb) == 0) continue; // already exact in surv_bits!
                const uint32_t cr = rx + 1u;
                const uint8_t ct = join_taint(tx, e.taint);
                bool ch = false;
                if ((rbits[yw] & yb) == 0) {
                    rbits[yw] |= yb;
                    rrow[y] = cr;
                    trow[y] = ct;
                    ch = true;
                } else {
                    if (cr < rrow[y]) {
                        rrow[y] = cr;
                        ch = true;
                    }
                    const uint8_t mt = meet_taint(trow[y], ct);
                    if (mt != trow[y]) {
                        trow[y] = mt;
                        ch = true;
                    }
                }
                if (ch && kg->scratch_in_q[y] == 0u) {
                    kg->scratch_in_q[y] = 1u;
                    kg->scratch_q.push_back(y);
                }
            }
        }
    }
    return 1;
}

DG_API int32_t dg_kg_query_reach(const dg_kg_t* kg, uint32_t u, uint32_t v, uint32_t* out_rank, uint8_t* out_taint) {
    if (!kg || u >= kg->num_nodes || v >= kg->num_nodes) return 0;
    const uint64_t* rbits = kg->reach_bits.data() + static_cast<size_t>(u) * kg->n_words;
    const size_t vw = static_cast<size_t>(v) >> 6;
    const uint64_t vb = 1ull << (v & 63u);
    if ((rbits[vw] & vb) == 0) {
        if (out_rank) *out_rank = 0u;
        if (out_taint) *out_taint = DG_TAINT_UNTRUSTED;
        return 0;
    }
    const size_t idx = static_cast<size_t>(u) * kg->num_nodes + v;
    if (out_rank) *out_rank = kg->ranks[idx];
    if (out_taint) *out_taint = kg->taints[idx];
    return 1;
}

DG_API uint64_t dg_kg_total_reach_pairs(const dg_kg_t* kg) {
    if (!kg) return 0ull;
    return bitset_popcount(kg->reach_bits.data(), kg->reach_bits.size());
}

DG_API uint64_t dg_kg_epoch(const dg_kg_t* kg) {
    return kg ? kg->epoch : 0ull;
}

DG_API int32_t dg_kg_full_rebuild_verify(const dg_kg_t* kg) {
    if (!kg) return 0;
    const uint32_t N = kg->num_nodes;
    std::vector<uint32_t> ref_rank(N, 0u);
    std::vector<uint8_t> ref_taint(N, DG_TAINT_UNTRUSTED);
    std::vector<uint32_t> q;
    q.reserve(N);

    for (uint32_t s = 0; s < N; ++s) {
        std::fill(ref_rank.begin(), ref_rank.end(), 0u);
        std::fill(ref_taint.begin(), ref_taint.end(), DG_TAINT_UNTRUSTED);
        // 1. Exact shortest hop rank via BFS
        q.clear();
        for (const auto& e : kg->out_edges[s]) {
            if (ref_rank[e.to] == 0u) {
                ref_rank[e.to] = 1u;
                q.push_back(e.to);
            }
        }
        for (size_t head = 0; head < q.size(); ++head) {
            const uint32_t x = q[head];
            for (const auto& e : kg->out_edges[x]) {
                if (ref_rank[e.to] == 0u) {
                    ref_rank[e.to] = ref_rank[x] + 1u;
                    q.push_back(e.to);
                }
            }
        }
        // 2. Exact trusted reachability via BFS over trusted edges only
        q.clear();
        for (const auto& e : kg->out_edges[s]) {
            if (e.taint == DG_TAINT_TRUSTED && ref_taint[e.to] != DG_TAINT_TRUSTED) {
                ref_taint[e.to] = DG_TAINT_TRUSTED;
                q.push_back(e.to);
            }
        }
        for (size_t head = 0; head < q.size(); ++head) {
            const uint32_t x = q[head];
            for (const auto& e : kg->out_edges[x]) {
                if (e.taint == DG_TAINT_TRUSTED && ref_taint[e.to] != DG_TAINT_TRUSTED) {
                    ref_taint[e.to] = DG_TAINT_TRUSTED;
                    q.push_back(e.to);
                }
            }
        }

        const uint64_t* rbits = kg->reach_bits.data() + static_cast<size_t>(s) * kg->n_words;
        const uint32_t* rrow = kg->ranks.data() + static_cast<size_t>(s) * N;
        const uint8_t* trow = kg->taints.data() + static_cast<size_t>(s) * N;
        for (uint32_t v = 0; v < N; ++v) {
            const bool bit_set = ((rbits[static_cast<size_t>(v) >> 6] >> (v & 63u)) & 1ull) != 0;
            const bool ref_reach = (ref_rank[v] > 0u);
            if (bit_set != ref_reach) return 0;
            if (rrow[v] != ref_rank[v]) return 0;
            if (ref_reach && trow[v] != ref_taint[v]) return 0;
        }
    }
    return 1;
}

} // extern "C"
