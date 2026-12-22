-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Core.PairFilters

/-!
# Results of Chen, Ding and Lu used in the proof

Statements from Appendix C of arXiv:2610.31571v2 (cited as CDL), at inverse temperature one.
They are proved in `Proofs/PairBound/Main.lean` and `Proofs/QuasiLocal/Estimates.lean`.
-/

@[expose] public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

/-- CDL (C.29) with (C.28) and `|h| ≤ 1`, after the Cauchy-Schwarz step (C.32), for a system of
qubits: the entropy derivative of a pair `V = V*`, `C* = -C` is at most the product of the
weighted integrals of the two filtered weighted commutators (C.27). The constant depends only
on `N`, by CDL Lemma C.4. Stated for `m` copies of a finite region and any Hermitian `D`. -/
def CDLPairBound : Prop :=
  ∀ N : ℕ, 5 ≤ N → ∃ C_N : ℝ, 0 < C_N ∧
    ∀ {m d q : ℕ} {Λ : Finset (Site d)} (D V C Y : TensorOp m d q Λ),
      D.IsHermitian → V.IsHermitian → Cᴴ = -C → Y.IsHermitian →
      |matPairEntDeriv D V C Y| ≤ C_N *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t V) Y)) *
        (∫ t : ℝ, ((1 + t ^ 2) ^ N)⁻¹ *
          hsNorm (weightedCommOp (gibbsState D) (entFilter D t C) Y))

/-- CDL (C.31) with `p₁ = p + d + 2`: locality of the filtered weighted commutators. -/
def CDLFilterLocality (d q r₀ : ℕ) (J : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d), y ∈ Λ →
      ∀ T : Op d q Λ, (T.IsHermitian ∨ Tᴴ = -T) → ∀ t : ℝ,
        let D := inducedHam I Λ
        quasilocalNorm p y (weightedCommOp (gibbsState D) (entFilter D t T)) ≤
          C * (1 + |t|) ^ (p + (d : ℝ) + 2) *
            quasilocalNorm (p + 3 * (d : ℝ) + 2) y (weightedCommOp (gibbsState D) T)

/-- CDL Lemma C.5, second display: the weighted commutators of the matrices (C.4) at one site
have uniformly bounded integrated squared quasi-local norm. -/
def CDLJumpBound (d q r₀ : ℕ) (J : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∃ C : ℝ, 0 < C ∧
    ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)) (y : Site d) (hy : y ∈ Λ),
      let D := inducedHam I Λ
      ∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0), ∑ r : Fin 2, ∫ z : ℝ,
        (quasilocalNorm p y (weightedCommOp (gibbsState D)
          (ckgPairJump D (onSitePauli hy u) r z))) ^ 2 ≤ C

end QuantumThermalization
