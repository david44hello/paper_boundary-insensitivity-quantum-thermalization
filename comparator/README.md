# Comparator check

This folder lets you compare the theorems of `../lean` with independent statements.

- `Challenge.lean` states all 24 theorems without proofs. It imports only the four definition files in `../lean/QuantumThermalization/Defs/`, which use the scalar functions in `Core/GaussianCKGAlgebra.lean`.
- `comparator.json` names the 24 theorems and the permitted axioms (`propext`, `Classical.choice`, `Quot.sound`).
- `lakefile.toml` is the package file for the comparison.

## 1. Build, source scan and axiom report

From `lean/`, with [elan](https://github.com/leanprover/elan) installed:

```bash
./scripts/check.sh
```

## 2. Kernel replay of every module

From `lean/`, after the build:

```bash
for mod in $(find QuantumThermalization -name '*.lean' | sed 's|\.lean$||; s|/|.|g' | LC_ALL=C sort); do
  lake env leanchecker -v "$mod"
  lake env leanchecker-paranoid -v "$mod"
done
```

The library has 94 modules. The root file `QuantumThermalization.lean` only imports.

## 3. `lake comparator`

Copy these files into one empty folder:

- `QuantumThermalization/`, `QuantumThermalization.lean`, `lean-toolchain` and `lake-manifest.json` from `lean/`
- `Challenge.lean`, `comparator.json` and `lakefile.toml` from `comparator/`

The folder also needs `.lake/packages` with the packages pinned in `lake-manifest.json`. Then run there:

```bash
lake comparator --config=comparator.json
lake comparator --config=comparator.json --paranoid
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
