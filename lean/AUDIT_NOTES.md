# Audit notes

- `CLAIM_MAP.tsv` maps 24 Lean theorems to the paper, one per row. 16 rows are for the 15 numbered results, 8 for supporting theorems.
- `AUDIT.md` is made by `scripts/audit.py` from Lean's own `#print axioms` reports. Permitted are `propext`, `Classical.choice` and `Quot.sound`.
- `FROZEN_STATEMENTS_SHA256SUMS` locks the files in `QuantumThermalization/Defs/`, `QuantumThermalization/Core/GaussianCKGAlgebra.lean`, `Paper/Statements.lean` and `../comparator/Challenge.lean`.
- `PrintAxioms.lean` prints the statement and the axioms of the main theorems.

From `lean/`:

```bash
./scripts/check.sh --test
./scripts/check.sh
lake env lean PrintAxioms.lean
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
