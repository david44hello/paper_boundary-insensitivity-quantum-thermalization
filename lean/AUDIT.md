# Kernel axiom audit

Lean reported dependencies for 24 distinct declarations in 24 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `QuantumThermalization.concrete_interaction_nonempty` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_excitation_comparison_and_entropy_splitting` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_gaussian_ckg_algebra` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_lattice_and_coloring` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_log_replacement_powers_stormer_and_renyi` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_rank_doubling_and_local_log_scale` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_sitewise_ckg_stationarity_and_detailed_balance` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.core_sparse_product_and_multiscale_lift` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_1_2_local_estimates` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_2_1_local_logarithm_test` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_2_2_one_insertion` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_3_1_ordered_sparse_products` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_3_2_local_infinitesimal_lift` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_4_1_low_energy_probe` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_5_1_local_entropy_gradient` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_6_1_rank_doubling` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_6_2_terminal_sector_entropy` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.lem_7_1_regional_relaxation_and_poisson` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.prop_4_2_every_large_exponent` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.prop_4_2_excitation_comparison` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.prop_6_3_preliminary_polylog_lsi` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.thm_1_1_equivalence_and_preparation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.thm_3_3_first_transport_unitary` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `QuantumThermalization.thm_7_2_uniform_tensor_l2_lsi_and_mlsi` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
