# Reproducing the Lean checks

## Requirements

Python 3.10 or later, standard library only, Git, and Lean and Lake 4.32.0. The Lean commit is `8c9756b28d64dab099da31a4c09229a9e6a2ef35`. The project was run on macOS arm64. Use a short path on a volume with ample free space. The already-built upstream checkout used for the recorded run occupies about 52 GiB including its Lake build and packages. Time and space depend heavily on the state of those libraries.

Work in the extracted `wilson-gap-lean` directory. The scripts reject unexpected files outside `.replay/` apart from Python's bytecode cache and Finder metadata. Recompile LaTeX in another directory. To use a non-default Lean installation, pass `--bin /absolute/path/to/lean-4.32.0/bin` to each Lean command. Otherwise the program sets `ELAN_TOOLCHAIN` from [lean-toolchain](../lean-toolchain) and uses the executables on PATH.

## Source checks and exact finite certificates

```sh
python3 replay.py check
python3 test_replay.py
python3 certificates.py
python3 fractional.py
python3 replay.py prepare
```

`check` verifies the file hashes, the local import closure, axiom-query counts and a supplemental lexical screen. It is not a Lean parser. The Python tests include negative controls for changed inputs and unexpected axioms. The two certificate programs regenerate exact rational inequalities and compare them with the Lean source. `prepare` restores and checks ten pinned Git snapshots under `.replay/YM`. It uses no earlier author ZIPs, external repositories or Mathlib binary cache. The packs are shallow source snapshots of the declared commits.

## Main replay

```sh
python3 replay.py full --jobs 1
python3 replay.py kernel
python3 replay.py quick --jobs 1
```

`full` normally runs Lake's Mathlib cache command and builds the required YM imports, then compiles all 237 local files into a fresh object directory. For a build without the Mathlib cache request, use `full --no-cache`. The standard toolchain, build utilities and any assets requested by upstream build steps remain the responsibility of that installation. An offline source restore alone does not install Lean.

`kernel` loads the resulting objects, obtains the axiom set of each root, and replays its reachable local declarations in a fresh Lean environment with the external libraries already loaded. The driver checks the types and universe parameters of external dependencies and rejects new local axioms, unsafe or partial local declarations in that closure, and name collisions. It does not replay the external libraries from source. The root list is in [replay.py](../replay.py). `--objects` is for a trusted, matching local build only. A matching source replay is the appropriate way to establish provenance of compiled objects.

`quick` validates the full build's hashes, then recompiles the two original endpoint files and 70 additions using the remaining baseline objects. It compares all resulting object digests and axiom-query answers with `full` in the same work directory. Existing output directories are moved aside with timestamps on a new run.

For a smaller audit use `base` then `kernel-base` for 167 modules and the original two roots. Use `core` then `kernel-core` for 168 modules including the short SU(2) route. The `su2` command checks 169 modules, adding the public construction and its example. Building just `base` does not prepare the 70 extensions for `quick`.

For an existing, trusted, clean checkout at the pinned revision, including the correct Lake packages, use the same arguments on all passes. Here `YM_DIR` must point to the checkout, and `BUILD_DIR` to a separate writable work directory.

```sh
python3 replay.py full   --work "$BUILD_DIR" --upstream "$YM_DIR" --jobs 1
python3 replay.py kernel --work "$BUILD_DIR" --upstream "$YM_DIR"
python3 replay.py quick  --work "$BUILD_DIR" --upstream "$YM_DIR" --jobs 1
```

## Local evidence recorded 21 December 2026

| Scope | Lean files | Axiom queries | Warnings | Result |
|---|---:|---:|---:|---|
| R2 closure | 167 | 478 | 118 | All 167 object digests match the R2 record |
| Article | 237 | 771 | 119 | Source compilation passed |
| Short recompile | 72 | 298 | 3 | All objects and query responses match |

The R2 replay also checked the terminal signatures. The original kernel pass found 1,519 local declarations for two roots and 3,696 external references. The full kernel pass found 2,227 local declarations for 112 roots and 4,099 external references. Of 771 distinct queries, 768 reported the full set `propext`, `Classical.choice`, `Quot.sound`. Two reported two members and one reported a single member. Warnings are retained. The single additional warning beyond R2 is an unused section variable in `CenterCycle.lean`.

The article replay used pinned, already built upstream dependencies, including a Mathlib cache. On that machine one sequential source pass took 33 min 39 s, kernel replay 1 min 23 s and the short recompile 6 min 36 s. These exclude the original upstream setup. The full kernel replay loads two complete environments and needs more memory than compilation. In a separate rerun on Linux with 15 GB of memory it ran out of memory and did not finish, although all 237 modules compiled and passed Lean's own `leanchecker`. Compiling every dependency from source took about nine hours there, on four cores. No bitwise guarantee is made for different machines or toolchains.

- [Full manifest](../evidence/full.json) and [short manifest](../evidence/quick.json) contain the source and object digests, query sets and timings for each file.
- [Kernel log](../evidence/kernel.log), [R2 kernel log](../evidence/r2-kernel.log), [R2 object hashes](../evidence/r2-objects.sha256) and [warning headers](../evidence/warnings.txt) make the boundaries explicit.
- The printed endpoint terms are in [ConditionalEndpoint.log](../evidence/ConditionalEndpoint.log) and [ConditionalActorEndpoint.log](../evidence/ConditionalActorEndpoint.log).

The hash inventory detects accidental changes after packaging. It is not a digital signature. Reproducibility does not establish a physical upper bound or scientific priority.
