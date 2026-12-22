# What to Read

This guide explains what the Lean 4 formalization proves, what each input structure assumes, where the Lean proof takes a different algebraic route from the printed proof, and how the repository was independently checked.

## 1. Scope of Verified Claims (23 Mapped Declarations)

All 23 declarations in `QuantumThermalization/Paper/Statements.lean` (indexed in `CLAIM_MAP.tsv`) are type-checked in Lean 4 using only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or custom `axiom` declarations:

- **9 `PROVED` unconditionally from Mathlib (0 input bundles):**
  1. `core_lattice_and_coloring` — lattice geometry on `ℤ^d`, ball/neighborhood volumes, residue coloring, and uniform `d`-dimensional decay sum.
  2. `core_gaussian_ckg_algebra` — Section 1.1 Gaussian CKG scalar, overlap shift, hyperbolic detailed balance, mixed-term, filter shift, `sinhc` tangent, Sylvester, and modular identities.
  3. `core_log_replacement_powers_stormer_and_renyi` — Section 5 logarithm replacement `(5.1)`, Rényi-2 Jensen inequality, and full noncommuting matrix Powers–Størmer inequality.
  4. `core_rank_doubling_and_local_log_scale` — rank-doubling divided-difference upper bound, Abel summation, classical KL nonnegativity, pair-grouping `log 2` bound, and Lemma 2.1 local-log scale optimization.
  5. `core_sparse_product_and_multiscale_lift` — ordered sparse product Lyapunov bound (Lemma 3.1) and dyadic multiscale residual recursion (Lemma 3.2).
  6. `core_excitation_comparison_and_entropy_splitting` — `ballExc` identities `(4.4)`, two-scale excitation comparison `N ≤ C A`, local action–energy inequality `(4.3)`, binary-tree orthogonal entropy splitting, and typical-projection asymptotic limit.
  7. `core_sitewise_ckg_stationarity_and_detailed_balance` — sitewise Gaussian CKG Schrödinger stationarity, Heisenberg stationarity, KMS detailed balance, and annihilator vanishing on every finite Hermitian `D` and Hermitian coupling `u`.
  8. `lem_3_1_ordered_sparse_products` — locality preservation for ordered products of sparse classes in both conjugation directions, for doubled superoperators and physical unitaries, under stretched-exponential and polynomial decay.
  9. `concrete_interaction_nonempty` — explicit `zeroInteraction` witness inhabiting `Interaction d q r₀ J` for all `d`, `q ≥ 1`, `r₀`, and `J ≥ 0`.

- **14 `PROVED GIVEN` explicit input structures in `QuantumThermalization/Defs/ExternalInputs.lean`** (with the paper's exponential screening condition `HasExpScreening` kept strictly separate as an ordinary theorem premise where applicable):
  - `lem_1_2_local_estimates` — inputs `(LR, FA, CDL)`
  - `lem_2_1_local_logarithm_test` — inputs `(LR, FA, QI, CDL)`
  - `lem_2_2_one_insertion` — inputs `(LR, SF)` + theorem premise `HasExpScreening`
  - `lem_3_2_local_infinitesimal_lift` — inputs `(LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `thm_3_3_first_transport_unitary` — inputs `(LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `lem_4_1_low_energy_probe` — inputs `(LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `prop_4_2_excitation_comparison` — inputs `(LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `lem_5_1_local_entropy_gradient` — inputs `(QI)` + theorem premise `HasExpScreening`
  - `lem_6_1_rank_doubling` — inputs `(RD)`
  - `lem_6_2_terminal_sector_entropy` — inputs `(QI)` + theorem premise `HasExpScreening`
  - `prop_6_3_preliminary_polylog_lsi` — inputs `(RD, LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `lem_7_1_regional_relaxation_and_poisson` — inputs `(RD, LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `thm_7_2_uniform_tensor_l2_lsi_and_mlsi` — inputs `(RD, LR, FA, QI, SF, CDL)` + theorem premise `HasExpScreening`
  - `thm_1_1_equivalence_and_preparation` — inputs `(RD, LR, FA, QI, SF, CDL)`

- **Separate companion theorem in `Proofs/PaperResults.lean` (outside the 23 comparator targets):**
  - `QuantumThermalization.proof_prop_4_2_all_large_exponents` (`Proofs/PaperResults.lean:277`) proves Proposition 4.2 Part (2) for every real exponent `p₀ > d + 1`, discharging its internal premises (`Theorem 3.3` and `Lemma 4.1`) and remaining conditional on `HasExpScreening Fam` and the five input bundles `(LR, FA, QI, SF, CDL)`.

## 2. Input Structures and Their Literature Sources

All assumptions are isolated in six structures in `QuantumThermalization/Defs/ExternalInputs.lean` (the paper's `HasExpScreening` hypothesis is NOT part of these bundles):

1. `RankDoublingInputs` (`RD`, lines 48–68): Daleckii–Krein first and second Fréchet trace derivatives on finite-dimensional Hermitian matrices (Bhatia, *Matrix Analysis*; Daleckii–Krein 1956). Hermitian Eckart–Young is proved in pure Mathlib.
2. `ClassicalFourierInputs` (`FA`, lines 72–82): classical 1D real-time Fourier integral identities for `tanh(a/4)` and `sech(a/4)` (standard contour integration).
3. `QuantumInfoInputs` (`QI`, lines 86–131): exactly eight finite-dimensional matrix/complex-analysis inequalities:
   - Quantum Pinsker inequality (`‖ρ - σ‖₁² ≤ 2 D_rel(ρ ‖ σ)`)
   - Klein's trace monotonicity inequality
   - Löwner logarithm monotonicity
   - Fannes–Audenaert entropy continuity
   - Araki–Lieb subsystem entropy inequality
   - Polar-factor proximity estimate
   - Hermitian-dilation absolute-value Hilbert–Schmidt bound
   - Raw Cauchy `csc²` strip integral estimate on `0 ≤ Re w ≤ 1`
4. `LiebRobinsonInputs` (`LR`, lines 138–219): finite-range lattice Lieb–Robinson propagation (Lieb–Robinson 1972; Nachtergaele–Sims), uniform Duhamel propagation for contractive centered semigroups, finite-dimensional Picard–Lindelöf unitary ODE propagation, and contraction-semigroup trace-mixing iteration.
5. `SpectralFlowInputs` (`SF`, lines 226–261): finite-dimensional spectral-flow factorization and norm bounds following Rouzé–Stilck França v2 Lemma 3.1 and Proposition 3.2, eqs. (3.2)–(3.10) at their inverse temperature `β = 2` (including the sign convention for reversed time), together with ordinary variation of constants (Duhamel) for the perturbation comparison. Locality and uniformity in unbounded exterior Hamiltonians `K` are proved in `Proofs/Lemma22.lean`.
6. `CitedCKGAndCDL` (`CDL`, lines 282–433): results from Chen–Kastoryano–Gilyén (`arXiv:2311.09207v2`, CKG) and Chen–Ding–Lu (`arXiv:2610.31571v2`, CDL):
   - General Lindblad semigroup state preservation (single and `m`-copy) and unital complete contractivity of subset sums of site Heisenberg Lindbladians — kept distinct from sitewise Gaussian CKG stationarity, KMS detailed balance, and annihilator vanishing, which are proved unconditionally in `Proofs/SitewiseWiring.lean`.
   - `[CKG Theorem I.1; CDL Lemma 3.1]`: Dirichlet-form identity `Re ⟨Y, A[D] Y⟩ = ckgDirichlet D Y`.
   - `[CDL Lemma 2.1, (2.10)–(2.12)]`: `L²` LSI implies sandwiched Rényi-2 contraction on single-copy and `m`-copy systems.
   - `[CDL Theorem 3.3, pp. 25–26]`: proof-based general tensor-power channel theorem converting uniform `m`-copy sandwiched Rényi-2 contraction (with state-preserving powers, product action, and common contraction factor `a ∈ (0, 1]` across all `m ≥ 1`) into single-copy relative-entropy contraction at factor `a` (applied in `Proofs/Theorem72.lean:1053–1062` inside `hasUniformMLSI_of_hasUniformTensorL2LSI`).
   - `[CDL Appendix C: Lemmas C.2/(C.4)/(C.9), C.3/(C.12)–(C.15)/(C.32), C.5, C.6]`: modular potential, instantaneous Lindblad pair decomposition, path derivative, and single-pair filter bounds.
   Two of these inputs carry the cited lemmas over to the site insertions of the paper, by an argument of the paper: `cdl_lem_c2_c5_decomp` (splitting of the generator, including the rotation) and `cdl_lem_c3_path_deriv` (entropy derivative along an insertion).

**Inputs that the paper argues itself.** The following inputs are assumed in Lean and not formalized, although the paper gives an argument for them:

- `hamiltonian_lr_comm` and `duhamel_semigroup_lr` (propagation bounds of Lemma 1.2(c))
- `complex_strip_csc2_integral` (contour bound in the proof of Lemma 2.1)
- `SpectralFlowInputs` (spectral flow formulas for Lemma 2.2)
- `picard_lindelof_unitary_ode` (locality of the unitary propagators, Section 3)
- `cdl_lem_c2_c5_decomp` and `cdl_lem_c3_path_deriv` (Section 7)
- `cdl_lem_c3_single_pair`, in its form for several independent copies (Section 7)
- `trace_mixing_iteration` (iteration of trace mixing, Lemma 7.1)
- `daleckii_krein_second_deriv` (Lemma 6.1), `abs_hs_lipschitz` (Lemma 5.1), and `araki_lieb_subsystem` (Lemma 6.2)

The header comments in `ExternalInputs.lean` describe the inputs too narrowly. The list in this guide is the accurate one.

## 3. Where the Lean Proof Takes an Alternate Route

- **Second-transport purification tangent (Theorem 7.2, Section 7.2):** Whereas the paper decomposes the purification tangent using a Gaussian-filtered commutator and CKG parent term, the Lean proof uses the exact hyperbolic spectral multipliers defined in `Proofs/Theorem72.lean:5805–5817`:
  - `gEffFn a := if a = 0 then 1 else Real.tanh (a / 4) / (a / 4)`
  - `wFn a := -(1 / 4) * (if a = 0 then 0 else (1 - (Real.cosh (a / 4))⁻¹) / (a / 4))`
  - `sechFn a := (Real.cosh (a / 4))⁻¹`
  together with the pure-Mathlib scalar identity `second_transport_scalar_identity` (`Proofs/Theorem72.lean:5843`):
  `2 * Real.sinh (a / 4) * wFn a - (1 / 2) * gEffFn a = -(1 / 2) * ckgSinhc (a / 4)`.
  Real-time Fourier representations (`adFunc_sech_eq_integral`, `adFunc_gEff_eq_integral`, `adFunc_wFn_eq_integral`, `Proofs/Theorem72.lean:6020–6427`) and Lieb–Robinson propagation (`Proofs/Theorem72Assembly.lean`) give stretched-exponential locality for the exact skew-adjoint Hermiticity-preserving generator `secondTransportGen` (`hasDerivAt_gibbsPurif_eq_secondTransportGen`, `Proofs/Theorem72.lean:7039`).
- **Theorem 7.2 module map:**
  - `Proofs/Theorem72.lean`: MLSI from tensor-power `L²` LSI (`:1041`), `D = 0` base case (`:1965`), quasilocal commutator/conjugation bounds (`:2752, :3203`), ball-excitation control (`:4327`), unitary ODE path (`:4881`), and hyperbolic tangent identity (`:5843–7039`).
  - `Proofs/Theorem72Assembly.lean` & `Proofs/Theorem72Sec6End.lean`: subregion restriction, Lieb–Robinson localization, centered Poisson application via `Lemma 7.1` on subregions (`Fam.closed_subregion`), and `second_transport_local_generator_exists` (`:1295`).
  - `Proofs/Theorem72Final.lean`: per-insertion entropy change via CDL Appendix C + Mean Value Theorem (`:955`), `D = 0` base-case transport (`:1934`), telescoping over all site insertions and independent copies (`:2068`), final energy comparison via Proposition 4.2 Part (1), and uniform MLSI (`:2450`).
- **Theorem 1.1 (`Proofs/Theorem11.lean`):** Assembles the 4-way equivalence (using universe-0 `pinsker_type0` from `Core/LocalLogStrip.lean`) and canonical purification preparation directly from Theorem 7.2 and Lemma 3.2 (`:1270`).

## 4. Verification Summary

- **Independent checker runs on the shipped `lean/` and `comparator/` sources (frozen statements verified by `lean/FROZEN_STATEMENTS_SHA256SUMS`):**
  - **Cold build & axiom audit:** clean build from empty on Lean `v4.35.0` passed; `scripts/audit.py` verified all 23 mapped rows in `AUDIT.md` (SHA-256 `64d71fd2`), and an independent joint probe verified 86 declarations (the 23 mapped rows plus 63 additional names including `proof_prop_4_2_all_large_exponents`), all using exclusively `[propext, Classical.choice, Quot.sound]`.
  - **Native per-module kernel replay:** both native `leanchecker -v` and native `leanchecker-paranoid -v` accepted all 52 declaring modules under `QuantumThermalization/` (`QuantumThermalization.lean` root declares no constants; all 159 module data files matched).
  - **Full `leanexport` verification (`3,600` distinct safe project names plus dependencies; `61,582` records; `701,848,928` bytes; SHA-256 `10b7c2f9...`; 3 `unsafe` compiler helpers excluded) — all seven checker runs passed:**
    1. Native `leanchecker` from export (`61,582` records)
    2. Native `leanchecker-paranoid` from export (`61,582` records)
    3. `Lean4Lean` (`61,579` declarations by its quotient convention)
    4. `con-leche` in verified mode (`61,582` declarations)
    5. `con-ron` in verified mode (`61,582` declarations)
    6. Bundled NanoDa (`63,780` declarations by its inductive convention; 0 type errors, printer warning on axiom-list display)
    7. Standalone NanoDa `0.4.32` (binary SHA-256 `9b5b5be4...`; `63,780` declarations by its inductive convention; 0 type errors, printer warning on axiom-list display)
  - **`lake comparator` (all 23 locked targets):** all three modes passed all 23 targets — standard mode (`--config=comparator.json`), paranoid mode (`--config=comparator.json --paranoid`), and standalone `nanoda 0.4.32` mode (`--config=external.json`, verified `0.4.32` executable `9b5b5be4...`).
- **Replay scope note:** Both `leanchecker` and `leanexport` exclude `unsafe`/`partial` compiler helpers (3 helpers here) by design; safe theorem declarations cannot depend on them, and all safe proofs are checked.
- For comparator settings (including `external.json` for standalone `nanoda 0.4.32`), see `../comparator/README.md`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
