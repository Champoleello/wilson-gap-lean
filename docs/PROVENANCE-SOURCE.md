# Provenance and boundaries

## Identifying the proof

The author attributed the unpublished software to Andrea Lelio Ciampolillo in R2. [origin.tsv](../metadata/origin.tsv) records one SHA-256 per Lean module, split into `R2` (167) and `extension` (70). One of the 70, `MixingSU2`, is labelled `extension-restricted-to-slices` because only its results on opposite time slices are included here. [baseline.tsv](../metadata/baseline.tsv) gives the exact transitive import closure of the two historical terminal statements in this version. All the baseline sources are byte-identical to the files in the author's R2 review ZIP. Its SHA-256 is `d1842969a5f6720c269e9c6653238ffa704c1c585bd3454511a5f1268311bbd9`.

The older 175-module route and R2 have identical source bytes for 164 modules, including both endpoints. R2 replaces the proofs or dependencies in `OrderedOS`, `OSCriterion` and `SmearedOS`. The latter two contain shortened parts of the earlier project supplement. The R2 import of `HeatGram` supports `OSBandFromSigns`. Eight historical modules lie outside the new closure. They are `ActualSpan`, `CenteredOS`, `DensePVM`, `FlooredTransferLimit`, `LaplaceBand`, `P1EveryPhaseActualBand`, `P1PhaseAverageBand` and `P1PhaseThermalFloorBridge`. The vacuous M = 5 fixture is excluded. Historical file headers that refer to the unbundled pin describe the source files’ imports. This distribution additionally provides the original dependency snapshots as separate Git packs.

Only the modules reachable from `WindowSU2`, `GibbsSU2`, `MixingSU2` and `MixingOpposite` are included here. This keeps speculative research on successive projections and unsmeared lines outside the paper. No proof of the physical upper bound is included.

## What previous checks covered

The two early internal audit reports share the same P1-5 log. The SHA-256 in both copies is `f27fde5ba5e8b32901a77f18bdc67ed67c47d9968ee3f510fb6d70d293d783e8`. They do not constitute independent replays of that part. In P1-6, check A also reused compiled objects produced by check B. The two checks are not independent.

A separate AI-assisted report, requested by the author, dated 19 December 2026 and titled “Thread 1 — Replay da zero del pacchetto P1 6/6”, recorded PASS WITH RESERVATIONS on 175 modules and 503 axiom queries. Its reservations concerned the provenance of the recovered material, the fact that a replay does not certify the physical meaning of the statements, and the tools Comparator and lean4checker, which were not run. The report is cited as a check of that version only. The older evidence is kept out of this distribution. The [new local verification](VERIFICATION.md) covers the exact 167 R2 sources and all 70 additions.

## Imported mathematics and code

The [earlier criterion](https://github.com/anaxia-research/4Y-M/blob/37e093c90fa2b488ce9c360aa3416a5a80c35dae/Paper-2/source/sec/06e_continuum.tex#L11-L36) is attributed to Bhattacharjee and collaborators. The phase spaces, fields, reconstruction, gauge data and original construction are imported from [the pinned Wilson project](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464). Compare the exact terminal statement in [ConditionalActorEndpoint.lean](../lean/ConditionalActorEndpoint.lean). The spectrum of the concrete construction is used through its typed interfaces.

The [kernel driver](../kernel.lean) adapts [VerifyJoint.lean](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/VerifyJoint.lean). It checks local proofs above a precompiled dependency boundary. It does not rerun an upstream challenge verifier.

Source packs provide the ten revisions in [sources.json](../metadata/sources.json). License texts and file-level notices are present in the restored trees. See the [Wilson license](../sources/YM-LICENSE), [notice](../sources/YM-NOTICE), [third-party credits](../sources/YM-THIRD_PARTY.md), whose links to `NOTICE` and `LICENSE` refer here to `YM-NOTICE` and `YM-LICENSE`, and [additional license texts](../sources/third_party_licenses/). The Cli project identifies MIT as its project license. The other eight Lake packages identify Apache-2.0 at project level. Third-party terms and file-level notices remain in effect. [LICENSE](../LICENSE) and [NOTICE](../NOTICE) describe the original code and the separate manuscript.

## Research and review status

The author, an undergraduate physics student at the University of Turin, managed the work of generative AI systems (Astra 6.3 and Claude Opus 5.6), directing them where possible. The proofs, the Lean code and the documents were produced with AI. OpenAI Codex assisted with the extensions, replay software, literature comparison and writing. The author checked the output by comparing the AI systems with one another, rerunning Lean and rereading the steps. No expert has reviewed the manuscript. Two early internal checks share the P1-5 log, one reused compiled objects of the other in P1-6, and they are not independent of each other. A separate AI-assisted check requested by the author, dated 19 December 2026, reported PASS WITH RESERVATIONS on the earlier 175-module version. The 237-module run documented here is the author’s local run. No peer review or claim to have resolved the Yang–Mills problem is implied.

The reference list in [the article](../paper/p1.pdf) identifies exact source revisions. It does not assert a global priority search or validate all results of the referenced projects.
