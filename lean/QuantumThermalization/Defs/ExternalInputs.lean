-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import QuantumThermalization.Defs.GaussianCKG

/-!
# Explicitly cited external results and textbook matrix-analysis inputs

Organized into 6 minimal per-theorem bundles so each paper result takes ONLY the external
hypotheses it genuinely uses, with zero paper-specific deductions smuggled in:
1. `RankDoublingInputs`: Daleckii–Krein first and second Fréchet trace-derivative formulas
   for `f(u) = u² log u²` on finite-dimensional Hermitian matrices (the sole external
   input for Lemma 6.1; Hermitian Eckart–Young is proved in pure Mathlib).
2. `ClassicalFourierInputs`: the two classical 1D scalar Fourier transforms of `tanh(a/4)`
   and `sech(a/4)` (zero matrices or paper deductions).
3. `QuantumInfoInputs`: finite-dimensional quantum information inequalities (quantum
   Pinsker, Klein monotonicity, Löwner–Heinz `log`, Fannes–Audenaert continuity,
   Araki–Lieb subsystem entropy bound, polar-factor proximity, Bhatia–Kittaneh `|·|`
   Hilbert–Schmidt Lipschitz) and the raw Cauchy residue `csc²` strip integral on
   `0 ≤ Re w ≤ 1`.
4. `LiebRobinsonInputs`: standard finite-range Hamiltonian Lieb–Robinson commutator bound
   (no exterior `K`), uniform Duhamel propagation for contractive centered semigroups,
   finite-dimensional Picard–Lindelöf unitary ODE propagation (with continuity), and
   contraction-semigroup trace-mixing iteration.
5. `SpectralFlowInputs`: pure finite-dimensional (non-lattice) real-time Hastings–Wen
   matrix ODE factorization `O'(t) = -½ Φ_{M₀ + t V}(V) O(t)` and its Duhamel comparison.
6. `CitedCKGAndCDL`: exact cited results from Chen–Kastoryano–Gilyén (`arXiv:2311.09207v2`,
   CKG Theorem I.1) and Chen–Ding–Lu (`arXiv:2610.31571v2`, CDL Lemma 2.1, Lemma 3.1,
   general tensor-channel Theorem 3.3, and instantaneous single-pair Appendix C Lemmas
   C.2/(C.4)/(C.9), C.3/(C.12)–(C.15)/(C.32), C.5, C.6) using the concrete `pairEntDeriv`
   functional of `GaussianCKG.lean`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### Bundle 1: Finite-dimensional matrix calculus for rank doubling (Lemma 6.1) -/

/-- Exact textbook Daleckii–Krein Fréchet trace-derivative formulas for `f(u) = u² log u²`
on finite-dimensional Hermitian matrices (the sole external calculus input for Lemma 6.1;
Hermitian Eckart–Young is proved in pure Mathlib). -/
structure RankDoublingInputs where
  /-- First Fréchet trace derivative of `t ↦ Re Tr(f(Y + t Z₁))` at `t = 0` for all
  Hermitian `Y, Z₁` (valid even when `Y` is singular). -/
  daleckii_krein_first_deriv : ∀ {m : ℕ} (Y Z₁ : Matrix (Fin m) (Fin m) ℂ),
    Y.IsHermitian → Z₁.IsHermitian →
    HasDerivAt (fun t : ℝ => Complex.re (cfc fEntScalar (Y + (t : ℂ) • Z₁)).trace)
      (Complex.re (hsInner Z₁ (cfc fEntDeriv Y))) 0
  /-- Second Fréchet trace derivative of `t ↦ Re Tr(f(Y + t Z₁))` at invertible Hermitian `Y`,
  expressed in any unitary eigenbasis `U` with `Y = U diag(y) Uᴴ`. -/
  daleckii_krein_second_deriv : ∀ {m : ℕ} (Y Z₁ U : Matrix (Fin m) (Fin m) ℂ)
    (y : Fin m → ℝ),
    Y.IsHermitian → Z₁.IsHermitian → IsUnitaryMat U →
    Y = U * Matrix.diagonal (fun i => (y i : ℂ)) * Uᴴ →
    (∀ i : Fin m, y i ≠ 0) →
    let Zhat := Uᴴ * Z₁ * U
    HasDerivAt
      (fun t : ℝ => Complex.re (hsInner Z₁ (cfc fEntDeriv (Y + (t : ℂ) • Z₁))))
      (∑ j : Fin m, ∑ k : Fin m,
        ‖Zhat j k‖ ^ 2 * fEntDivDiff (y j) (y k)) 0

/-! ### Bundle 2: Classical 1D scalar Fourier identities -/

/-- Exact 1D scalar Fourier transform identities for `tanh(a/4)` and `sech(a/4)`
(classical partial-fraction / rectangular contour integrals; zero matrices). -/
structure ClassicalFourierInputs where
  /-- `tanh(a/4) = 4 ∫_0^∞ sin(a t) / sinh(2π t) dt`. -/
  tanh_fourier_integral : ∀ a : ℝ,
    Real.tanh (a / 4) =
      4 * ∫ t in Set.Ioi (0 : ℝ), Real.sin (a * t) / Real.sinh (2 * Real.pi * t)
  /-- `sech(a/4) = 2 ∫_{-∞}^∞ cos(a v) / cosh(2π v) dv`. -/
  sech_fourier_integral : ∀ a : ℝ,
    (Real.cosh (a / 4))⁻¹ =
      2 * ∫ v : ℝ, (Real.cosh (2 * Real.pi * v))⁻¹ * Real.cos (a * v)

/-! ### Bundle 3: Finite-dimensional quantum information and Cauchy strip integral -/

/-- Standard textbook finite-dimensional quantum information inequalities and the
raw Cauchy residue `csc²` strip integral on `0 ≤ Re w ≤ 1`. -/
structure QuantumInfoInputs (d q : ℕ) where
  /-- Quantum Pinsker inequality (`‖ρ - σ‖₁² ≤ 2 D_rel(ρ ‖ σ)`). -/
  quantum_pinsker : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : Matrix n n ℂ), IsState ρ → σ.PosDef → σ.trace = 1 →
      (trNorm (ρ - σ)) ^ 2 ≤ 2 * relEnt ρ σ
  /-- Klein / Peierls–Bogoliubov eigenvalue monotonicity (`A ≤ B → Re Tr e^A ≤ Re Tr e^B`). -/
  klein_trace_exp_mono : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ), A.IsHermitian → B.IsHermitian → A ≤ B →
      Complex.re (matExp A).trace ≤ Complex.re (matExp B).trace
  /-- Löwner–Heinz operator monotonicity of `log` on positive definite matrices. -/
  lowner_log_mono : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ), A.PosDef → B.PosDef → A ≤ B →
      matLog A ≤ matLog B
  /-- Fannes–Audenaert finite-dimensional entropy continuity. -/
  fannes_audenaert : ∀ (Λ : Finset (Site d)) (ρ₁ ρ₂ : Op d q Λ),
    IsState ρ₁ → IsState ρ₂ →
      let δ := trNorm (ρ₁ - ρ₂) / 2
      |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
        2 * δ * ((Λ.card : ℝ) * (q : ℝ) * Real.log 2) + 2 * Real.log 2
  /-- Araki–Lieb subsystem entropy bound: two states with identical reduced state on `Λ \ S`
  have von Neumann entropies differing by at most `2 |S| q log 2`. -/
  araki_lieb_subsystem : ∀ (Λ S : Finset (Site d)) (_hS : S ⊆ Λ)
    (ρ₁ ρ₂ : Op d q Λ), IsState ρ₁ → IsState ρ₂ →
      partialTrace (X := Λ \ S) ρ₁ = partialTrace (X := Λ \ S) ρ₂ →
      |relEnt ρ₁ (gibbsState (0 : Op d q Λ)) - relEnt ρ₂ (gibbsState (0 : Op d q Λ))| ≤
        2 * (S.card : ℝ) * (q : ℝ) * Real.log 2
  /-- Matrix polar decomposition proximity for near-unitary operators (`‖A - U‖ ≤ ‖A*A - I‖`). -/
  polar_factor_near_unitary : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 → opNorm (Aᴴ * A - 1) ≤ ε →
      ∃ U : Matrix n n ℂ, IsUnitaryMat U ∧ opNorm (A - U) ≤ ε
  /-- Bhatia–Kittaneh Hermitian-dilation absolute-value Lipschitz bound
  (`‖|V| - |W|‖₂ ≤ √2 ‖V - W‖₂`). -/
  abs_hs_lipschitz : ∀ {n : Type*} [Fintype n] [DecidableEq n] (V W : Matrix n n ℂ),
    hsNorm (cfc Real.sqrt (Vᴴ * V) - cfc Real.sqrt (Wᴴ * W)) ≤ Real.sqrt 2 * hsNorm (V - W)
  /-- Raw Cauchy residue `csc²` strip integral on `0 ≤ Re w ≤ 1`: integrating
  `π² csc²(π(w - x)) G(w)` around the closed unit strip for bounded analytic `G` and
  `0 < x < 1/2` gives
  `‖G'(x)‖₁ ≤ (π / 2) ∫_{-∞}^∞ ‖G(iv) - G(1+iv)‖₁ / (sin²(π x) + sinh²(π v)) dv`. -/
  complex_strip_csc2_integral : ∀ {n : Type*} [Fintype n] [DecidableEq n]
    (G G' : ℂ → Matrix n n ℂ) (M x : ℝ),
    0 < M → 0 < x → x < 1 / 2 →
    (∀ w : ℂ, 0 ≤ w.re → w.re ≤ 1 → HasDerivAt G (G' w) w ∧ trNorm (G w) ≤ M) →
    trNorm (G' x) ≤
      (Real.pi / 2) * ∫ v : ℝ,
        trNorm (G (Complex.I * (v : ℂ)) - G (1 + Complex.I * (v : ℂ))) /
          (Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * v) ^ 2)

/-! ### Bundle 4: Lieb–Robinson propagation, Duhamel ODEs, and contraction mixing -/

/-- Standard finite-range Hamiltonian Lieb–Robinson commutator bound (no exterior `K`),
uniform Duhamel propagation for contractive centered semigroups, finite-dimensional
Picard–Lindelöf unitary ODE propagation, and contraction-semigroup trace-mixing iteration. -/
structure LiebRobinsonInputs (d q r₀ : ℕ) (J : ℝ) where
  /-- Standard finite-range Hamiltonian Lieb–Robinson constants `(C_lr, v_lr, c_lr)`
  (depending only on `(d, q, r₀, J)`). -/
  C_lr : ℝ
  v_lr : ℝ
  c_lr : ℝ
  hC_lr : 0 < C_lr
  hv_lr : 0 < v_lr
  hc_lr : 0 < c_lr
  /-- Standard finite-range Hamiltonian Lieb–Robinson commutator bound for all `t : ℝ`
  (unperturbed induced Hamiltonian `inducedHam I Λ`; the exterior-`K` ball cut is proved
  in `Proofs` by Duhamel). -/
  hamiltonian_lr_comm : ∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d))
    (hX : X ⊆ Λ) (O : Op d q X) (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
    IsUnitaryMat W →
    let D := inducedHam I Λ
    let Oe := alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O)
    let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
    opNorm (Oe * Wy - Wy * Oe) ≤
      C_lr * opNorm O * ∑ z ∈ X, Real.exp (v_lr * |t| - c_lr * (l1Dist z y : ℝ))
  /-- Uniform Duhamel propagation for unital completely contractive semigroups generated by
  sums of centered terms with uniformly bounded norm and exponentially decaying shells
  killing the identity (constants `(C_p, v_p, c_p)` depend ONLY on `(d, C_sh, c_sh)`,
  uniformly over all finite regions `Λ`). -/
  duhamel_semigroup_lr : ∀ (C_sh c_sh : ℝ), 0 < C_sh → 0 < c_sh →
    ∃ C_p v_p c_p : ℝ, 0 < C_p ∧ 0 < v_p ∧ 0 < c_p ∧
      ∀ (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (L_site : ∀ x ∈ Λ, SuperOp d q Λ),
        (∀ x (hx : x ∈ Λ), superOpCBNorm (L_site x hx) ≤ C_sh) →
        (∀ (S : Finset (Site d)) (hS : S ⊆ Λ) (t : ℝ), 0 ≤ t →
          superOpCBNorm (expSuperOp (∑ x ∈ S.attach, L_site x.1 (hS x.2)) t) ≤ 1) →
        (∀ x (hx : x ∈ Λ) (j : ℕ), ∃ Φ : SuperOp d q Λ,
          SuperOpSupportedIn (ball Λ x j) (Finset.filter_subset _ _) Φ ∧
          Φ 1 = 0 ∧ superOpCBNorm (L_site x hx - Φ) ≤ C_sh * Real.exp (-c_sh * (j : ℝ))) →
        ∀ (O : Op d q X) (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
          0 ≤ t → IsUnitaryMat W →
          let Ltot := ∑ x ∈ Λ.attach, L_site x.1 x.2
          let Oe := expSuperOp Ltot t (embedOp hX O)
          let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
          opNorm (Oe * Wy - Wy * Oe) ≤
            C_p * opNorm O * ∑ z ∈ X, Real.exp (v_p * t - c_p * (l1Dist z y : ℝ))
  /-- Finite-dimensional Picard–Lindelöf unitary ODE existence/uniqueness + Duhamel
  localization on `SuperOp d q Λ`: for a continuous, skew-adjoint, Hermiticity-preserving
  generator `G : ℝ → SuperOp d q Λ` on `[0, 1]` with `HasDerivAt Ω (G s (Ω s)) s` and
  continuous skew-adjoint ball approximants `Gr`, the unique mutually inverse unitary
  propagators `U, Uinv` satisfy `U (Ω 0) = Ω 1` and inherit the same ball error bound. -/
  picard_lindelof_unitary_ode : ∀ (Λ : Finset (Site d)) (x : Site d)
    (Ω : ℝ → Op d q Λ) (G : ℝ → SuperOp d q Λ) (C_g c_g θ : ℝ),
    0 < C_g → 0 < c_g → 0 < θ → θ ≤ 1 →
    (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) →
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) →
    (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
      (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
        superOpHSNorm (G s - Gr s) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ))) →
    ∃ U Uinv : SuperOp d q Λ,
      IsDoubledUnitary U ∧ IsDoubledUnitary Uinv ∧
      U.comp Uinv = LinearMap.id ∧ Uinv.comp U = LinearMap.id ∧
      PreservesHermitian U ∧ PreservesHermitian Uinv ∧
      U (Ω 0) = Ω 1 ∧
      ∀ r : ℕ, ∃ Ur UrInv : SuperOp d q Λ,
        IsDoubledUnitary Ur ∧ IsDoubledUnitary UrInv ∧
        Ur.comp UrInv = LinearMap.id ∧ UrInv.comp Ur = LinearMap.id ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Ur ∧
        SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) UrInv ∧
        superOpHSNorm (U - Ur) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ) ∧
        superOpHSNorm (Uinv - UrInv) ≤ C_g * Real.exp (-c_g * (r : ℝ) ^ θ)
  /-- Standard contraction-semigroup trace-mixing iteration: if `sup_ρ ‖e^{t₀ L_*} ρ - σ‖₁ ≤ 1/4`,
  iterating on positive/negative parts of traceless Hermitian `ρ - σ` gives
  `‖e^{t L_*} ρ - σ‖₁ ≤ 8 exp(-c_iter * t / t₀)` for all `t ≥ 0`. -/
  c_iter : ℝ
  hc_iter : 0 < c_iter
  trace_mixing_iteration : ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (t₀ : ℝ),
    D.IsHermitian → 0 < t₀ →
    (∀ ρ : Op d q Λ, IsState ρ → trNorm (evolveState D t₀ ρ - gibbsState D) ≤ 1 / 4) →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      trNorm (evolveState D t ρ - gibbsState D) ≤ 8 * Real.exp (-c_iter * t / t₀)

/-! ### Bundle 5: Pure finite-dimensional Hastings–Wen matrix ODE (non-lattice) -/

/-- Pure finite-dimensional (non-lattice) real-time Hastings–Wen matrix ODE
`O'(t) = -½ Φ_{M₀ + t V}(V) O(t)`, `O(0) = 1`, where `Φ_M(V) = hwFilter M V`,
with its standard norm bounds, functoriality under `embedOp`, and Duhamel comparison.
(Locality and uniformity in unbounded exterior `K` are proved in `Proofs/Lemma22.lean`
from this ODE and `LiebRobinsonInputs`.) -/
structure SpectralFlowInputs where
  /-- Unique solution `O_s` of `O'(t) = -½ Φ_{M₀ + t V}(V) O(t)`, `O(0) = 1`. -/
  hwFactor : ∀ {n : Type} [Fintype n] [DecidableEq n],
    Matrix n n ℂ → Matrix n n ℂ → ℝ → Matrix n n ℂ
  /-- Inverse `O_s⁻¹` of the Hastings–Wen ODE solution. -/
  hwFactorInv : ∀ {n : Type} [Fintype n] [DecidableEq n],
    Matrix n n ℂ → Matrix n n ℂ → ℝ → Matrix n n ℂ
  hwFactor_mul_inv : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₀ V : Matrix n n ℂ) (s : ℝ), M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    hwFactor M₀ V s * hwFactorInv M₀ V s = 1
  hwFactor_inv_mul : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₀ V : Matrix n n ℂ) (s : ℝ), M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    hwFactorInv M₀ V s * hwFactor M₀ V s = 1
  /-- Imaginary-time factorization `e^{-(M₀ + s V)} = O_s e^{-M₀} O_s*`. -/
  hwFactor_exp : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₀ V : Matrix n n ℂ) (s : ℝ), M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    matExp (-(M₀ + (s : ℂ) • V)) = hwFactor M₀ V s * matExp (-M₀) * (hwFactor M₀ V s)ᴴ
  hwFactor_opNorm : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₀ V : Matrix n n ℂ) (s : ℝ), M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    opNorm (hwFactor M₀ V s) ≤ Real.exp (opNorm V / 2)
  hwFactorInv_opNorm : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₀ V : Matrix n n ℂ) (s : ℝ), M₀.IsHermitian → V.IsHermitian → |s| ≤ 1 →
    opNorm (hwFactorInv M₀ V s) ≤ Real.exp (opNorm V / 2)
  /-- Functoriality under unital *-embedding `embedOp`: solving the ODE with embedded
  coefficients equals embedding the subsystem ODE solution. -/
  hwFactor_embedOp : ∀ {d q : ℕ} {B Λ : Finset (Site d)} (hB : B ⊆ Λ)
    (M_B V_B : Op d q B) (s : ℝ), M_B.IsHermitian → V_B.IsHermitian → |s| ≤ 1 →
    hwFactor (embedOp hB M_B) (embedOp hB V_B) s = embedOp hB (hwFactor M_B V_B s)
  /-- Variation-of-constants (Duhamel) comparison between two Hastings–Wen ODEs sharing `V`. -/
  hwFactor_duhamel_compare : ∀ {n : Type} [Fintype n] [DecidableEq n]
    (M₁ M₂ V : Matrix n n ℂ) (ε : ℝ),
    M₁.IsHermitian → M₂.IsHermitian → V.IsHermitian → 0 ≤ ε →
    (∀ t ∈ Set.Icc (-1 : ℝ) 1,
      opNorm (hwFilter (M₁ + (t : ℂ) • V) V - hwFilter (M₂ + (t : ℂ) • V) V) ≤ ε) →
    ∀ s : ℝ, |s| ≤ 1 →
      opNorm (hwFactor M₁ V s - hwFactor M₂ V s) ≤ (1 / 2 : ℝ) * Real.exp (opNorm V) * ε

/-! ### Bundle 6: Exact cited results from CKG (arXiv:2311.09207v2) and CDL (arXiv:2610.31571v2) -/

/-- Exact cited results from Chen–Kastoryano–Gilyén (`arXiv:2311.09207v2`, CKG) and
Chen–Ding–Lu (`arXiv:2610.31571v2`, CDL):
1. `[CKG Theorem I.1; CDL Lemma 3.1]`: CPTP/unital-contractive semigroup properties and
   Dirichlet-form identity `Re ⟨Y, A[D] Y⟩ = ckgDirichlet D Y` (sitewise stationarity,
   KMS detailed balance, and annihilator vanishing are proved unconditionally in
   `QuantumThermalization.Proofs.SitewiseWiring`).
2. `[CDL Lemma 2.1, (2.10)–(2.12)]`: `L²` LSI with constant `C₂` implies sandwiched Rényi-2
   contraction at rate `2 / C₂` (single copy and `m ≥ 1` independent copies).
3. `[CDL Theorem 3.3]`: general tensor-power channel theorem — for any faithful state `σ`
   fixed by a channel `Φ` whose `m`-fold tensor powers `Φ^{(m)}` preserve states and
   contract sandwiched Rényi-2 divergence at common factor `a ∈ (0, 1]` for all `m ≥ 1`,
   `Φ` contracts relative entropy at factor `a`.
4. `[CDL Appendix C: Lemmas C.2/(C.4)/(C.9), C.3/(C.12)–(C.15)/(C.32), C.5, C.6]`:
   using the concrete `pairEntDeriv` functional, `HasDerivWithinAt ... (Set.Icc 0 1) s₀`,
   explicit integrability, and center `y ∈ Λ` quantified BEFORE the vector-independent
   single-pair filters `(P, Q, w)`.
Zero paper-specific deductions appear here. -/
structure CitedCKGAndCDL (d q r₀ : ℕ) (J : ℝ) where
  /-- `[CKG Theorem I.1]`: the Gaussian CKG semigroup preserves states on single and
  `m`-copy systems, and every subset sum of site Heisenberg Lindbladians generates a
  unital completely contractive semigroup. -/
  ckg_evolve_preserves_state : ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t → IsState (evolveState D t ρ)
  ckg_tensor_evolve_preserves_state : ∀ (m : ℕ), 1 ≤ m →
    ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
      ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
        IsState (tensorEvolveState (m := m) D t ρ)
  ckg_subset_heis_contractive : ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ)
    (D : Op d q Λ), D.IsHermitian → ∀ (t : ℝ), 0 ≤ t →
      superOpCBNorm (expSuperOp (∑ x ∈ S.attach, ckgLHeisSite D (hS x.2)) t) ≤ 1
  /-- `[CKG Theorem I.1; CDL Lemma 3.1]`: `Re ⟨Y, A[D] Y⟩ = ckgDirichlet D Y`. -/
  cdl_lem_3_1_dirichlet : ∀ (Λ : Finset (Site d)) (D : Op d q Λ), D.IsHermitian →
    ∀ (Y : Op d q Λ), Complex.re (hsInner Y (ckgParent D Y)) = ckgDirichlet D Y
  /-- `[CDL Lemma 2.1, (2.10)–(2.12)]` (single copy). -/
  cdl_lem_2_1_single : ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : Op d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState D) ≤ C₂ * ckgDirichlet D Y) →
    ∀ (ρ : Op d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (evolveState D t ρ) (gibbsState D) ≤
        Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState D)
  /-- `[CDL Lemma 2.1, (2.10)–(2.12)]` (`m ≥ 1` independent tensor copies). -/
  cdl_lem_2_1_tensor : ∀ (m : ℕ), 1 ≤ m → ∀ (Λ : Finset (Site d)) (D : Op d q Λ) (C₂ : ℝ),
    D.IsHermitian → 0 < C₂ →
    (∀ Y : TensorOp m d q Λ, Y.IsHermitian → hsNorm Y = 1 →
      relEnt (Y * Y) (gibbsState (tensorHam (m := m) D)) ≤
        C₂ * tensorDirichlet (m := m) D Y) →
    ∀ (ρ : TensorOp m d q Λ), IsState ρ → ∀ (t : ℝ), 0 ≤ t →
      renyi2 (tensorEvolveState (m := m) D t ρ) (gibbsState (tensorHam (m := m) D)) ≤
        Real.exp (-2 * t / C₂) * renyi2 ρ (gibbsState (tensorHam (m := m) D))
  /-- `[CDL Theorem 3.3]` (general tensor-power channel theorem): for any faithful fixed
  state `σ` and any channel `Φ` with `m`-fold tensor powers `Φm` preserving states and
  contracting sandwiched Rényi-2 divergence at common factor `a ∈ (0, 1]` for all `m ≥ 1`,
  `Φ` contracts relative entropy at factor `a`. -/
  cdl_thm_3_3_tensor_renyi2_to_relent : ∀ (Λ : Finset (Site d)) (σ : Op d q Λ)
    (Φ : SuperOp d q Λ) (Φm : ∀ m : ℕ, TensorSuperOp m d q Λ) (a : ℝ),
    σ.PosDef → σ.trace = 1 → Φ σ = σ → 0 < a → a ≤ 1 →
    (∀ (m : ℕ), 1 ≤ m → ∀ (A : Fin m → Op d q Λ),
      Φm m (Matrix.of fun u v => ∏ c : Fin m, A c (u c) (v c)) =
        Matrix.of fun u v => ∏ c : Fin m, (Φ (A c)) (u c) (v c)) →
    (∀ (m : ℕ), 1 ≤ m → ∀ (ρ_m : TensorOp m d q Λ), IsState ρ_m →
      IsState (Φm m ρ_m) ∧
      renyi2 (Φm m ρ_m) (tensorProdOp (m := m) σ) ≤
        a * renyi2 ρ_m (tensorProdOp (m := m) σ)) →
    ∀ (ρ : Op d q Λ), IsState ρ → relEnt (Φ ρ) σ ≤ a * relEnt ρ σ
  /-- `[CDL Lemma C.6]`: uniform modular multiplier bound for `f = sech(ad_D / 4) P`,
  with `C_mod` depending ONLY on `(d, q, r₀, J, p)` before `I, Λ, x, y, s, P`. -/
  cdl_lem_c6_modular_potential : ∀ (p : ℝ), 0 ≤ p →
    ∃ C_mod : ℝ, 0 < C_mod ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d))
        (x y : Site d) (s : ℝ), y ∈ Λ → s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (P : Op d q Λ), P.IsHermitian →
          let D := partialInsertionHam I Λ y s
          let f := adFunc D (fun a => (Real.cosh (a / 4))⁻¹) P
          quasilocalNorm p x (weightedCommOp (gibbsState D) f) ≤
            C_mod * quasilocalNorm (p + 2 * (d : ℝ) + 2) x (leftMulOp P)
  /-- `[CDL Lemma C.2 (C.4), (C.9); Lemma C.5]`: instantaneous Lindblad pair decomposition
  of `G = ad_W + [M_f, -A[D]]` into continuous square-integrable Hermitian jump matrices
  `L_{y, j}(ω)` and commutators `C_{y, j}(ω) = [L_{y, j}(ω), f]`, with uniform integrated
  squared jump strength `≤ C_c5` per site `y` (`K_ckg, C_c5` depend only on `(d, q, r₀, J, p)`). -/
  cdl_lem_c2_c5_decomp : ∀ (p : ℝ), 0 < p →
    ∃ (K_ckg : ℕ) (C_c5 : ℝ), 0 < C_c5 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀
          let σ₀ := gibbsState D₀
          ∃ L : Site d → Fin K_ckg → ℝ → Op d q Λ,
            (∀ y ∈ Λ, ∀ j, Continuous (fun ω : ℝ => L y j ω)) ∧
            (∀ y ∈ Λ, ∀ j ω, (L y j ω).IsHermitian) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => (opNorm (L y j ω)) ^ 2)) ∧
            (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
              (fun ω : ℝ => (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2)) ∧
            (∀ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
              (quasilocalNorm p y (weightedCommOp σ₀ (L y j ω))) ^ 2 ≤ C_c5) ∧
            (∀ (W f : Op d q Λ), Wᴴ = -W → f.IsHermitian →
              ∃ W' : Op d q Λ, W'ᴴ = -W' ∧
                ∀ Z : Op d q Λ,
                  secondTransportGen D₀ W f Z = commOp W' Z +
                    ∑ y ∈ Λ, ∑ j : Fin K_ckg, ∫ ω : ℝ,
                      let C_op := L y j ω * f - f * L y j ω
                      (L y j ω * Z * C_op - C_op * Z * L y j ω))
  /-- `[CDL (C.10)–(C.12)]`: along a one-copy insertion `D(s) = partialInsertionHam I Λ z s`
  on copy `c` of `m` independent copies (with fixed Hermitian `D_other c'` on `c' ≠ c`),
  if both `Y(s)` and `Ω(s)` have within-`[0, 1]` derivative at `s₀ ∈ [0, 1]` given by
  `ad_{W'} + ∑ ∫ (V · C - C · V)` on copy `c` with explicitly integrable pair actions and
  concrete `pairEntDeriv`, then `relEnt (Y(s)²) (σ(s))` has within-`[0, 1]` derivative at `s₀`
  equal to `∑ y ∈ Λ, ∑ j, ∫ ω, pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀)`. -/
  cdl_lem_c3_path_deriv : ∀ {m : ℕ} (_hm : 1 ≤ m) (c : Fin m)
    (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d) (_hz : z ∈ Λ)
    (s₀ : ℝ) (_hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1)
    (D_other : Fin m → Op d q Λ) (_hD_other : ∀ c', (D_other c').IsHermitian)
    (Y : ℝ → TensorOp m d q Λ) (W' : Op d q Λ) (K : ℕ)
    (V C : Site d → Fin K → ℝ → Op d q Λ),
    let D (s : ℝ) : Op d q Λ := partialInsertionHam I Λ z s
    let Dm (s : ℝ) : TensorOp m d q Λ :=
      ∑ c' : Fin m, embedCopy c' (if c' = c then D s else D_other c')
    (∀ s ∈ Set.Icc (0 : ℝ) 1, (Y s).IsHermitian ∧ hsNorm (Y s) = 1) →
    W'ᴴ = -W' →
    (∀ y ∈ Λ, ∀ j ω, (V y j ω).IsHermitian ∧ (C y j ω)ᴴ = -(C y j ω)) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable (fun ω : ℝ => opNorm (V y j ω) * opNorm (C y j ω))) →
    (∀ y ∈ Λ, ∀ j, ∀ Z : TensorOp m d q Λ, MeasureTheory.Integrable (fun ω : ℝ =>
      embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
      embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))) →
    (∀ y ∈ Λ, ∀ j, MeasureTheory.Integrable
      (fun ω : ℝ => pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))) →
    let Gstep (Z : TensorOp m d q Λ) : TensorOp m d q Λ :=
      commOp (embedCopy c W') Z +
      ∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ,
        (embedCopy c (V y j ω) * Z * embedCopy c (C y j ω) -
         embedCopy c (C y j ω) * Z * embedCopy c (V y j ω))
    HasDerivWithinAt Y (Gstep (Y s₀)) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => gibbsPurif (Dm s)) (Gstep (gibbsPurif (Dm s₀))) (Set.Icc (0 : ℝ) 1) s₀ →
    HasDerivWithinAt (fun s => relEnt (Y s * Y s) (gibbsState (Dm s)))
      (∑ y ∈ Λ, ∑ j : Fin K, ∫ ω : ℝ, pairEntDeriv c (D s₀) (V y j ω) (C y j ω) (Y s₀))
      (Set.Icc (0 : ℝ) 1) s₀
  /-- `[CDL Lemma C.3, (C.12)–(C.15), (C.32)]`: single-pair entropy-derivative bound at
  a chosen center `y ∈ Λ` (quantified BEFORE the filters, matching CDL p. 41 & p. 45),
  with vector-independent filters `(P α, Q α)`, nonnegative density `w α ≥ 0`, and exact
  product of quasi-local norms at `p + 3d + 2` (constant `C_c3` depends only on
  `(d, q, r₀, J, p)` before `I, Λ, z, s₀, y, V, C`). -/
  cdl_lem_c3_single_pair : ∀ (p : ℝ), 0 < p →
    ∃ C_c3 : ℝ, 0 < C_c3 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (z : Site d), z ∈ Λ →
        ∀ (s₀ : ℝ), s₀ ∈ Set.Icc (0 : ℝ) 1 →
          let D₀ := partialInsertionHam I Λ z s₀
          let σ₀ := gibbsState D₀
          ∀ (y : Site d), y ∈ Λ →
            ∀ (V C : Op d q Λ), V.IsHermitian → Cᴴ = -C →
              ∃ (P Q : ℝ → Op d q Λ) (w : ℝ → ℝ),
                (∀ α, 0 ≤ w α) ∧
                (∀ {m : ℕ}, 1 ≤ m → ∀ (c : Fin m) (Y : TensorOp m d q Λ),
                  Y.IsHermitian → hsNorm Y = 1 →
                  MeasureTheory.Integrable (fun α : ℝ => w α *
                    ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                     (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
                  |pairEntDeriv c D₀ V C Y| ≤
                    (1 / 2 : ℝ) * ∫ α : ℝ, w α *
                      ((hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (P α)) Y)) ^ 2 +
                       (hsNorm (embedCopySuperOp c (weightedCommOp σ₀ (Q α)) Y)) ^ 2)) ∧
                MeasureTheory.Integrable (fun α : ℝ => w α *
                  ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                   (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2)) ∧
                ∫ α : ℝ, w α *
                  ((quasilocalNorm p y (weightedCommOp σ₀ (P α))) ^ 2 +
                   (quasilocalNorm p y (weightedCommOp σ₀ (Q α))) ^ 2) ≤
                  C_c3 * quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ V) *
                    quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp σ₀ C)

end QuantumThermalization
