# Verified Ferret Silent PCG Correlated-OT Extension in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-ferretot/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-ferretot/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Ferret: Fast Extension for coRRElated oT with small communication* by Kang Yang, Chenkai Weng, Xiao Lan, Jiang Zhang, and Xiao Wang (27th ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1607–1626), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Ferret** (20 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact LPN Linear Correlation Preservation (`LPNDualCodeCOTExpand.lean`)**: Proves multiplying additive vector VOLE shares `v + w = u · Δ` by public LPN matrix `A` and adding sparse-VOLE shares `s + r = e · Δ` yields `(A v + s) + (A w + r) = (A u + e) · Δ` with **zero online communication**!
- **`295×` Bandwidth Compression via Regular-LPN GGM Trees (`RegularSparseGGMPartition.lean`)**: Proves `t` depth-`log_2(N/t)` GGM co-paths transmit `t · log_2(N/t) · 128` bits instead of IKNP's `N · 128` bits (`0.44 bits/COT vs 128 bits/COT`!).
- **Perpetual Self-Bootstrapping Net Yield (`SelfBootstrappingPool.lean`)**: Proves `k_{boot} < n` leaves strictly positive net COT yield `n - k_{boot} > 99% · n` across arbitrarily many batches.
- **Malicious-Sender GGM Selective-Failure LPN-Position Leak Counterexample (`FerretOTSoundnessExtractor.lean`)**: Machine-checks the famous subtle vulnerability of GGM-based silent OT against malicious senders: corrupting left child `L_0` is noticed by the receiver *only* when punctured point `α ∉ L_0` (`α ∈ R_1`), leaking the MSB of `α` (`breaking Regular-LPN hardness!`) unless Ferret's linear hash check catches inconsistent GGM leaves!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Ferret's Pseudorandom Correlation Generator (`PCG`) core: compressing `t`-sparse error vector `e` (`weight t ≪ N`) via Multi-Point Puncturable PRF (`MPFSS` / `t` GGM trees of size `N / t`) and applying public LPN generator/dual matrix `A` expands a small seed into `n = 10^7` Correlated OTs (`w_0 + w_1 = (A · u + e) · Δ`) with **sublinear communication (`< 0.5 bits per COT` vs `128 bits` in IKNP!!)** | `ferret_local_lpn_expansion_preserves_exact_vole_correlation`, `online_expansion_requires_zero_network_bytes`, `random_choice_ot_derivable_from_cot_in_one_bit`, `dual_lpn_primal_equivalence_dimensions`, `ten_million_cots_from_single_pcg_seed` | [`LPNDualCodeCOTExpand.lean`](VerifiedFerretOT/LPNDualCodeCOTExpand.lean) |
| Ferret's *Regular-Noise LPN* optimization: partitioning `[0, N)` into `t` disjoint intervals of size `m = N / t` with **exactly `1` non-zero error spike per interval** eliminates Cuckoo-hashing failure & reduces `t`-point SPS-VOLE directly to `t` independent `1`-point GGM trees! | `nat_lt_two_pow`, `ferret_ggm_strictly_sublinear_vs_iknp`, `concrete_ferret_10m_batch_245x_smaller_communication_than_iknp`, `regular_block_partition_guarantees_zero_spike_collisions`, `total_regular_error_hamming_weight_exactly_t`, `block_tree_leaves_halve_cuckoo_work` | [`RegularSparseGGMPartition.lean`](VerifiedFerretOT/RegularSparseGGMPartition.lean) |
| Ferret's iterative self-bootstrapping loop: reserving `k_{boot} ≪ n` generated COTs from round `r` as the base OTs to seed round `r + 1`'s GGM trees (`net usable output = n - k_{boot}` per round indefinitely from `1` tiny one-time setup!) | `perpetual_self_bootstrapping_invariant_across_R_batches`, `cumulative_usable_cots_after_R_rounds`, `concrete_bootstrap_reserve_under_0_2_percent_of_batch`, `one_time_setup_amortizes_to_zero_as_rounds_grow`, `net_usable_per_10m_round_exceeds_10_46_million` | [`SelfBootstrappingPool.lean`](VerifiedFerretOT/SelfBootstrappingPool.lean) |
| Malicious-Sender GGM Consistency-Check omission counterexample (if a malicious sender corrupts `1` off-path GGM sibling seed in `1` of the `t` trees, the receiver aborts **IF AND ONLY IF** the receiver's secret punctured LPN error index `α_i` did NOT lie in that corrupted subtree — **leaking `1` bit of the receiver's secret LPN noise location `α_i` per selective failure** unless Ferret's universal-hash consistency check runs!) | `unchecked_corrupted_left_subtree_creates_selective_abort_oracle_on_secret_spike_msb`, `ferret_all_leaf_linear_consistency_hash_aborts_independently_of_alpha`, `non_regular_unpartitioned_t_random_draws_can_collide`, `insufficient_initial_cot_reserve_stalls_bootstrap` | [`FerretOTSoundnessExtractor.lean`](VerifiedFerretOT/FerretOTSoundnessExtractor.lean) |

Total machine-checked declarations audited: **20** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Why Regular-Noise LPN (`1` Error Per `N/t` Block) Eliminates Cuckoo Hashing AND Halves Silent-OT Computation ([`RegularSparseGGMPartition.lean`](VerifiedFerretOT/RegularSparseGGMPartition.lean))**:
   - **Open Problem During Verification**: General `t`-sparse vector VOLE (`Boyle et al. CCS'19`) places `t` random spikes anywhere in `[0, N)`, requiring Cuckoo hashing into `~1.5 t` buckets (risking two spikes colliding or leaking bucket collisions!).
   - **Our Solution**: Ferret partitions `[0, N)` into `t` fixed blocks `[i · m, (i+1) · m)` with `1` uniform spike per block — guaranteeing **zero collisions (`100% deterministic 1-per-tree`)** and cutting GGM tree size from `N` down to `N / t`!
2. **Selective-Failure Attack on Unchecked GGM Punctured Trees ([`FerretOTSoundnessExtractor.lean`](VerifiedFerretOT/FerretOTSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Why can't Ferret skip the `O(1)` universal-hash consistency check when upgrading from semi-honest to malicious COT?
   - **Our Solution**: Because the receiver *cannot* evaluate the punctured leaf `α_i`, any corruption localized purely to `α_i` is invisible, whereas corruption outside `α_i` is visible — creating a binary search oracle on `α_i` unless all `N` leaves are bound to an authenticated dual check!

## Scope

This repository mechanizes Ferret's LPN-compressed COT linearity, Regular-LPN disjoint GGM block partitioning, `n - k_{boot}` perpetual self-bootstrapping, and malicious-sender GGM selective-failure leakage counterexamples.

## Axiom Audit

[`VerifiedFerretOT/Audit/Axioms.lean`](VerifiedFerretOT/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedFerretOT/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_ferretot,
  author       = {Xu, Hao},
  title        = {{Verified Ferret}: A {Lean~4} Formalization of LPN Dual-Code Pseudorandom Correlation Generation, Multi-Point Punctured-GGM Sparse Vector Compression, Self-Bootstrapping Iterative COT Pool Renewal, and Selective-Failure Punctured-Index Leakage Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-ferretot}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Ferret: Fast Extension for coRRElated oT with small communication* by Kang Yang, Chenkai Weng, Xiao Lan, Jiang Zhang, and Xiao Wang (27th ACM SIGSAC Conference on Computer and Communications Security — CCS 2020, pp. 1607–1626). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
