# From Wilson purity to phasewise spectral gaps in Lean: an independent formalization with an improved SU(2) rate and a single-torus equivalence

Andrea Lelio Ciampolillo · 1.0.1 · research software and preprint manuscript · December 2026

Archived on Zenodo: [doi:10.5281/zenodo.25632167](https://doi.org/10.5281/zenodo.25632167) (version 1.0.1). The DOI for all versions is [10.5281/zenodo.25632166](https://doi.org/10.5281/zenodo.25632166). To cite this work, see [CITATION.cff](CITATION.cff).

[Paper](paper/p1.pdf) · [LaTeX](paper/p1.tex) · [Italian guide](LEGGIMI.md) · [Reproduction](docs/VERIFICATION.md) · [Origin of the sources](docs/PROVENANCE-SOURCE.md)

## Result

For one Wilson family C, extraction f and table S the baseline endpoint assumes F (YM.Spec.Final C f S), L (YM.EveryPhase.Almanac F) and McircleAlong (wilsonFamily C) t₀. The last condition requires ψ ≤ 1/4097 uniformly in all sufficiently large volumes and, in each such volume, at all sufficiently fine cutoffs, with one common t₀ > 0. For every p ≥ p₀ there must be k₀(p) such that at every k ≥ k₀(p) some integer 3 ≤ P ≤ Dₖ t₀ works. At the coupling βₖ,ₚ and the common spatial side 2P, ψ = 2 log Z(2P,P) − log Z(2P,2P). In every phase the projection on energies in [0, log(63/32)/t₀) equals the vacuum projection and there is no spectrum in the open interval above zero and below that threshold. The physical uniform bound remains open.

The premise already forces a gap larger than 9/t₀, in physical units, on each finite test box ([FiniteSeed.witnessBox](lean/FiniteSeedGap.lean)). It must hold uniformly, and the theorem carries it to the larger volumes and to every phase.

The two quantifiers are nested. The period may vary with both indices. A successful box, a diagonal of boxes or a check at a single coupling cannot establish this premise. P1 **6/6** labels the completed parts of the conditional implication.

The original continuum criterion and constants have a [mathematical antecedent](https://github.com/anaxia-research/4Y-M/blob/37e093c90fa2b488ce9c360aa3416a5a80c35dae/Paper-2/source/sec/06e_continuum.tex#L11-L36). The proof imports the [pinned Wilson construction](https://github.com/yang-mills-group/OpenAI-YM-20261028/tree/3456e5e75cf8d4cd558955a5c7638fba2d68f464) and uses the phase projections of that construction. Section 8 of the paper compares the precise formalized statements, including [4Y-M](https://github.com/anaxia-research/4Y-M/blob/42c4c49c88bb668e69090d92db3cae737062948e/README.md#scope) and earlier and concurrent Lean reductions by other authors. [da Silva Junior](https://github.com/JoseClaudioSJr/yang-mills-mass-gap-lean/tree/523c908) already derives a gap and a single phase from the same rectangular defect with threshold 0.008, on the November revision of the construction. For the gap, the same repository relaxes the threshold to 0.058 at side at least 256, through a theorem of SYLforge. Our 1/18 is not the most permissive known threshold. Tests related to our two-slice and logarithmic-time results appear in [ururk](https://github.com/ururk/yang-mills-stress-gap/tree/9eff305) and [SYLforge](https://github.com/SYLforge/yang-mills-spectral-tests/tree/6235f22). No priority is claimed for the implication from a small purity defect to a gap. Sessford’s [earlier formalized route](https://github.com/Agience/entroptics-mass-gap/blob/e1f389cc82e136d1551c79c40ebf44ea33ba706d/research/paper/openai-route.tex) already derives [uniform decay of correlations](https://github.com/Agience/entroptics-mass-gap/blob/e1f389cc82e136d1551c79c40ebf44ea33ba706d/research/lean/MassGap/OpenAIBridgeK0.lean#L1283-L1320) from a different finite-volume seed on the same construction, under further named hypotheses. Version 5 of the Bhattacharjee et al. preprint is known to us only through its repository README.

## Where to start

All short Lean names below are in `YangMills.PurityGap`. The 167 original R2 sources and 70 additions are identified individually in [origin.tsv](metadata/origin.tsv).

| Question | Lean sources |
|---|---|
| What exactly is assumed and proved? | [Open interval](lean/ConditionalEndpoint.lean), [vacuum and projections](lean/ConditionalActorEndpoint.lean), [quantified premise](lean/McircleRectMatch.lean#L56) |
| Does the theorem apply to the defining representation of SU(2)? | [Direct specialization](lean/FundamentalSU2.lean), [SU2.everyPhase and SU2.context_exists](lean/SU2Endpoint.lean) |
| Are the construction data inhabited? | [SU2.example_at_full_order](lean/SU2Endpoint.lean) gives compatible F and L. [SU2.finite_positive](lean/GibbsSU2.lean) is a separate finite example at β = 2⁻²⁸, P = 4. |
| What improves at the same hypothesis? | [SU2.faster and SU2.gain](lean/FractionSU2.lean) yield log(780000)/((4/3)³ t₀). This is a lower bound, with ratio approximately 8.44938 to the original bound. |
| Can the premise use one torus? | [SU2.mixing_iff](lean/MixingSU2.lean) concerns existence of a time budget. [Opposite slices](lean/MixingOpposite.lean) uses a continuous insertion on the transfer cycle. |
| What if time grows with volume? | [SU2.log_late and SU2.log_selected](lean/WindowSU2.lean) separate a prescribed extraction from a selected one. The lower estimates [SU2.floor18](lean/FractionSU2.lean) and [SU2.barrier](lean/WindowSU2.lean) need a construction context and no success assumption. |
| How can a finite integral be bounded? | [Gibbs.wilson_width](lean/GibbsWilson.lean) and [Gibbs.exists_cap_iff](lean/GibbsCriterion.lean) use exact action means. |

## Run

Use the unpacked directory with Python 3.10+, Git, and Lean/Lake 4.32.0. All ten pinned source snapshots are included. Lean and compiled Mathlib caches are external. Keep extra files outside the distribution or inside `.replay/`.

```sh
python3 replay.py check
python3 test_replay.py
python3 replay.py prepare
python3 replay.py full
python3 replay.py kernel
python3 replay.py quick
```

The first two commands use Python only. The first compilation normally obtains a Mathlib cache. Use `--no-cache` to build the required dependencies from source. For an existing pinned installation, see the [detailed commands and limits](docs/VERIFICATION.md).

The author’s recorded local run checked all 237 modules, 771 axiom queries and 112 selected theorem roots. The short build matched all 72 recompiled objects and their axiom queries. See [warnings](evidence/warnings.txt) and [kernel output](evidence/kernel.log).

## Attribution and status

The author, an undergraduate physics student at the University of Turin, managed the work of generative AI systems (Astra 6.3 and Claude Opus 5.6), directing them where possible. The proofs, the Lean code and the documents were produced with AI. OpenAI Codex assisted with the extensions, replay software, literature comparison and writing. The author checked the output by comparing the AI systems with one another, rerunning Lean and rereading the steps. No expert has reviewed the manuscript. Two early internal checks share the P1-5 log, one reused compiled objects of the other in P1-6, and they are not independent of each other. A separate AI-assisted check requested by the author, dated 19 December 2026, reported PASS WITH RESERVATIONS on the earlier 175-module version. The 237-module run documented here is the author’s local run. No peer review or claim to have resolved the Yang–Mills problem is implied.

[LICENSE](LICENSE) applies to original project software. The paper is a separate manuscript with its own license, stated in [NOTICE](NOTICE). Upstream sources retain their licenses and notices, as described in [NOTICE](NOTICE).
