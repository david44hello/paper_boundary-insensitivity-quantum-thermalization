# Comparator Verification

This directory contains the independent `lake comparator` challenge specification for the 23 locked declarations in `QuantumThermalization.Paper.Statements`:

- `Challenge.lean` — standalone copy of all 23 target theorem statements with open proofs (importing the five shared definition modules under `QuantumThermalization/Defs/`).
- `comparator.json` — comparator configuration naming all 23 theorems and permitted axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lakefile.toml` — Lean 4 package manifest matching `../lean/lean-toolchain`.

## Reproducible Commands

### 1. Standard build, source scan, and `AUDIT.md` check

From `lean/` (with `elan` installed for the pinned `lean-toolchain` and `lean/AUDIT.md` present; `scripts/check.sh` is tracked executable and runs the source scan before the Lake build):

```bash
./scripts/check.sh
```

To compare `AUDIT.md` directly after building:

```bash
python3 -B scripts/audit.py
```

### 2. Independent per-module kernel replay (`leanchecker` and `leanchecker-paranoid`)

The root module `QuantumThermalization.lean` only re-exports submodules and declares no constants. From `lean/`, replay each of the 52 declaring modules under `QuantumThermalization/` with `-v` (checking each module's declarations with its imports, without `--fresh`):

```bash
for mod in $(find QuantumThermalization -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | LC_ALL=C sort); do
  lake env leanchecker -v "$mod"
  lake env leanchecker-paranoid -v "$mod"
done
```

### 3. `lake comparator` verification (staged fresh working directory)

Running `lake comparator` from `comparator/` alone lacks the five imported definition modules under `lean/QuantumThermalization/Defs/`, the solution library, `lean-toolchain`, and `lake-manifest.json`. Stage a fresh working directory by copying these files into the **root** of the staging directory (preserving `QuantumThermalization/` and dropping the `lean/` and `comparator/` prefixes):

- `QuantumThermalization/` (from `lean/QuantumThermalization/`, containing shared definitions and solution library)
- `QuantumThermalization.lean` (from `lean/QuantumThermalization.lean`)
- `lean-toolchain` (from `lean/lean-toolchain`)
- `lake-manifest.json` (from `lean/lake-manifest.json`)
- `Challenge.lean` (from `comparator/Challenge.lean`)
- `comparator.json` (from `comparator/comparator.json`)
- `lakefile.toml` (from `comparator/lakefile.toml`)

together with an in-tree `.lake/packages` matching the pinned Lean `v4.35.0` packages. Then run standard and paranoid modes:

```bash
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```

For standalone `nanoda 0.4.32` verification, make a copy `external.json` of `comparator.json` preserving all 23 `theorem_names`, `challenge_module`, `solution_module`, `definition_names`, and `permitted_axioms`, **remove** the `"enable_nanoda"` field entirely, and add `external_kernels.nanoda` pointing to the verified `nanoda 0.4.32` executable:

```json
  "external_kernels": {
    "nanoda": ["/path/to/nanoda/0.4.32/nanoda_bin"]
  }
```

Then run on the exact same staged directory:

```bash
lake comparator --config=external.json
```

Exact checker versions and run receipts are recorded in `../lean/WHAT_TO_READ.md`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
