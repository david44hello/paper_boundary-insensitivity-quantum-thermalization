-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.Lattice
public import QuantumThermalization.Defs.CoreTypes
public import QuantumThermalization.Defs.SpinAlgebra
public import QuantumThermalization.Defs.GaussianCKG
public import QuantumThermalization.Core.FactPackages
import QuantumThermalization.Proofs.Lemma12
public import QuantumThermalization.Proofs.Lemma21
import QuantumThermalization.Proofs.Lemma22
import QuantumThermalization.Proofs.Lemma31
import QuantumThermalization.Proofs.Lemma32
import QuantumThermalization.Proofs.Theorem33
import QuantumThermalization.Proofs.Lemma41
import QuantumThermalization.Proofs.Prop42
public import QuantumThermalization.Proofs.Lemma51
import QuantumThermalization.Proofs.Lemma62
import QuantumThermalization.Proofs.Prop63
import QuantumThermalization.Proofs.Lemma71
import QuantumThermalization.Proofs.Theorem72Sec6End
import QuantumThermalization.Proofs.Theorem72Final
import QuantumThermalization.Proofs.Theorem11

public section

namespace QuantumThermalization

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator MatrixOrder

theorem proof_lem_1_2_local_estimates {d q r₀ : ℕ} {J : ℝ}
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (CDL : SamplerFacts d q r₀ J) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        (∀ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ∧
          MeasureTheory.Integrable (fun p : ℝ × ℝ =>
            ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2 -
              ckgBLin DB hx u p.1 p.2)) ^ 2)) ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p * (superOpHSNorm (ckgBLin D hx u p.1 p.2)) ^ 2) ≤ C ∧
        Real.sqrt (∑ u ∈ Finset.univ.filter (fun u : Fin (4 ^ q) => u ≠ 0),
          ∫ p : ℝ × ℝ, ckgMuDensity p *
            (superOpHSNorm (ckgBLin D hx u p.1 p.2 - ckgBLin DB hx u p.1 p.2)) ^ 2) ≤
          C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ E : Finset (Site d)) (hE : E ⊆ Λ)
        (x : Site d) (hx : x ∈ Λ) (r : ℕ) (K : Op d q E),
        K.IsHermitian → Disjoint (ball Λ x r) E →
        let D := inducedHam I Λ + embedOp hE K
        let DB := embedOp (Finset.filter_subset _ _) (inducedHam I (ball Λ x r))
        superOpCBNorm (ckgLHeisSite D hx) ≤ C ∧
        superOpCBNorm (ckgLHeisSite D hx - ckgLHeisSite DB hx) ≤ C * Real.exp (-c * (r : ℝ))) ∧
      (∀ (I : Interaction d q r₀ J) (Λ X : Finset (Site d)) (hX : X ⊆ Λ) (O : Op d q X)
        (y : Site d) (hy : y ∈ Λ) (W : Op d q {y}) (t : ℝ),
        IsUnitaryMat W →
        let D := inducedHam I Λ
        let Wy := embedOp (Finset.singleton_subset_iff.mpr hy) W
        (0 ≤ t →
          opNorm (evolveHeis D t (embedOp hX O) * Wy - Wy * evolveHeis D t (embedOp hX O)) ≤
            C * opNorm O * ∑ z ∈ X, Real.exp (C * t - c * (l1Dist z y : ℝ))) ∧
        opNorm (alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O) * Wy -
          Wy * alphaConj D (Complex.I * (t : ℂ)) (embedOp hX O)) ≤
          C * opNorm O * ∑ z ∈ X, Real.exp (C * |t| - c * (l1Dist z y : ℝ))) :=
  lem_1_2_local_estimates_proved LR FA CDL

theorem proof_lem_2_2_one_insertion {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J) (LR : PropagationFacts d q r₀ J)
    (SF : SpectralFlowFacts)
    (hScreen : HasExpScreening Fam) (r_V : ℕ) (J_V : ℝ) (hJV : 0 ≤ J_V) :
    ∃ C c a : ℝ, 0 < C ∧ 0 < c ∧ 0 ≤ a ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d) (_hy : y ∈ Λ) (V : Op d q (ball Λ y r_V)) (s : ℝ),
          V.IsHermitian → opNorm V ≤ J_V → |s| ≤ 1 →
          ∀ (X E : Finset (Site d)) (_hX : X ⊆ Λ) (hE : E ⊆ Λ),
            X.Nonempty → E.Nonempty → Disjoint X E →
            ∀ (K : Op d q E), K.IsHermitian →
              let Ds := inducedHam I Λ + ((s : ℂ)) • embedOp (Finset.filter_subset _ _) V
              trNorm (partialTrace (X := X) (gibbsState (Ds + embedOp hE K) - gibbsState Ds)) ≤
                C * (X.card : ℝ) ^ a * Real.exp (-c * (setDist X E : ℝ)) :=
  lem_2_2_one_insertion_proved Fam LR SF hScreen r_V J_V hJV

theorem proof_lem_3_1_ordered_sparse_products {d q : ℕ} :
    (∀ (C c θ : ℝ), 0 < C → 0 < c → 0 < θ → θ ≤ 1 →
      ∃ (sep : ℕ), 1 ≤ sep ∧
        ∀ (M_cls : ℕ), 1 ≤ M_cls →
          ∃ (C' c' : ℝ), 0 < C' ∧ 0 < c' ∧
            ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
              classes.length ≤ M_cls →
              (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
              let centers := classes.flatten
              (∀ (V Vinv : Site d → SuperOp d q Λ),
                (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                  (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                  IsDoubledUnitary Vr ∧
                  SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                  superOpHSNorm (V x - Vr) ≤ C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                  (∃ Ψ₁ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                    superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ Ψ₂ : SuperOp d q Λ,
                    SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                    superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                      C' * (S.card : ℝ) * superOpHSNorm Φ * Real.exp (-c' * (r : ℝ) ^ θ))) ∧
              (∀ (W : Site d → Op d q Λ),
                (∀ x ∈ centers, IsUnitaryMat (W x)) →
                (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                  IsUnitaryMat Wr ∧
                  opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                    C * Real.exp (-c * (r : ℝ) ^ θ)) →
                let U_phys := centers.foldl (fun acc x => W x * acc) 1
                ∀ (O : Op d q S) (r : ℕ),
                  (∃ O₁ : Op d q (nbhd Λ S r),
                    opNorm (U_physᴴ * embedOp hS O * U_phys -
                      embedOp (Finset.filter_subset _ _) O₁) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)) ∧
                  (∃ O₂ : Op d q (nbhd Λ S r),
                    opNorm (U_phys * embedOp hS O * U_physᴴ -
                      embedOp (Finset.filter_subset _ _) O₂) ≤
                      C' * (S.card : ℝ) * opNorm O * Real.exp (-c' * (r : ℝ) ^ θ)))) ∧
    (∀ (p_out : ℝ), 0 < p_out →
      ∃ (p_in : ℝ), p_out < p_in ∧
        ∀ (C : ℝ), 0 < C →
          ∃ (sep : ℕ), 1 ≤ sep ∧
            ∀ (M_cls : ℕ), 1 ≤ M_cls →
              ∃ (C' : ℝ), 0 < C' ∧
                ∀ (Λ S : Finset (Site d)) (hS : S ⊆ Λ) (classes : List (List (Site d))),
                  classes.length ≤ M_cls →
                  (∀ cls ∈ classes, cls.Nodup ∧ (∀ x ∈ cls, x ∈ Λ) ∧
                    (∀ x ∈ cls, ∀ y ∈ cls, x ≠ y → sep ≤ l1Dist x y)) →
                  let centers := classes.flatten
                  (∀ (V Vinv : Site d → SuperOp d q Λ),
                    (∀ x ∈ centers, IsDoubledUnitary (V x) ∧ IsDoubledUnitary (Vinv x) ∧
                      (V x).comp (Vinv x) = LinearMap.id ∧ (Vinv x).comp (V x) = LinearMap.id) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Vr : SuperOp d q Λ,
                      IsDoubledUnitary Vr ∧
                      SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) Vr ∧
                      superOpHSNorm (V x - Vr) ≤ C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U := centers.foldl (fun acc x => (V x).comp acc) LinearMap.id
                    let Uinv := centers.reverse.foldl (fun acc x => (Vinv x).comp acc) LinearMap.id
                    ∀ (Φ : SuperOp d q Λ), SuperOpSupportedIn S hS Φ → ∀ (r : ℕ),
                      (∃ Ψ₁ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₁ ∧
                        superOpHSNorm ((Uinv.comp (Φ.comp U)) - Ψ₁) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ Ψ₂ : SuperOp d q Λ,
                        SuperOpSupportedIn (nbhd Λ S r) (Finset.filter_subset _ _) Ψ₂ ∧
                        superOpHSNorm ((U.comp (Φ.comp Uinv)) - Ψ₂) ≤
                          C' * (S.card : ℝ) * superOpHSNorm Φ * (1 + (r : ℝ)) ^ (-p_out))) ∧
                  (∀ (W : Site d → Op d q Λ),
                    (∀ x ∈ centers, IsUnitaryMat (W x)) →
                    (∀ x ∈ centers, ∀ r : ℕ, ∃ Wr : Op d q (ball Λ x r),
                      IsUnitaryMat Wr ∧
                      opNorm (W x - embedOp (Finset.filter_subset _ _) Wr) ≤
                        C * (1 + (r : ℝ)) ^ (-p_in)) →
                    let U_phys := centers.foldl (fun acc x => W x * acc) 1
                    ∀ (O : Op d q S) (r : ℕ),
                      (∃ O₁ : Op d q (nbhd Λ S r),
                        opNorm (U_physᴴ * embedOp hS O * U_phys -
                          embedOp (Finset.filter_subset _ _) O₁) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)) ∧
                      (∃ O₂ : Op d q (nbhd Λ S r),
                        opNorm (U_phys * embedOp hS O * U_physᴴ -
                          embedOp (Finset.filter_subset _ _) O₂) ≤
                          C' * (S.card : ℝ) * opNorm O * (1 + (r : ℝ)) ^ (-p_out)))) :=
  lem_3_1_ordered_sparse_products_proved

theorem proof_lem_3_2_local_infinitesimal_lift {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (SF : SpectralFlowFacts)
    (CDL : SamplerFacts d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (x : Site d), x ∈ Λ →
          let Ω (s : ℝ) : Op d q Λ := gibbsPurif (partialInsertionHam I Λ x s)
          ∃ G : ℝ → SuperOp d q Λ,
            (∀ X : Op d q Λ, ContinuousOn (fun s => G s X) (Set.Icc (0 : ℝ) 1)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ω (G s (Ω s)) s) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, PreservesHermitian (G s)) ∧
            (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (G s X) Y = -hsInner X (G s Y)) ∧
            (∀ r : ℕ, ∃ Gr : ℝ → SuperOp d q Λ,
              (∀ X : Op d q Λ, ContinuousOn (fun s => Gr s X) (Set.Icc (0 : ℝ) 1)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ X Y, hsInner (Gr s X) Y = -hsInner X (Gr s Y)) ∧
              (∀ s ∈ Set.Icc (0 : ℝ) 1,
                SuperOpSupportedIn (ball Λ x r) (Finset.filter_subset _ _) (Gr s) ∧
                superOpHSNorm (G s - Gr s) ≤
                  C * Real.exp (-c * (r : ℝ) ^ (((6 * d : ℕ) : ℝ)⁻¹)))) :=
  lem_3_2_local_infinitesimal_lift_proved Fam LR FA QI SF CDL hScreen

theorem proof_thm_3_3_first_transport_unitary {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (SF : SpectralFlowFacts)
    (CDL : SamplerFacts d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∃ C c θ : ℝ, 0 < C ∧ 0 < c ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∃ U Uinv : SuperOp d q Λ,
            IsFirstTransport (partialInsertionHam I Λ y s) C c θ U Uinv :=
  thm_3_3_first_transport_unitary_from_lem_3_2 Fam LR
    (proof_lem_3_2_local_infinitesimal_lift Fam LR FA QI SF CDL hScreen)

theorem proof_lem_4_1_low_energy_probe {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (SF : SpectralFlowFacts)
    (CDL : SamplerFacts d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C_star : ℝ, 0 < C_star ∧
        ∀ p : ℝ, 0 < p → ∃ R₀ : ℕ, 1 ≤ R₀ ∧
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ R : ℕ, R₀ ≤ R → ∀ (x : Site d), x ∈ Λ → ∀ (Y : Op d q Λ),
                  hsNorm Y = 1 →
                  ckgDirichletOn (B := ball Λ x R) (Finset.filter_subset _ _) D Y ≤
                    Real.exp (-C_star * (R : ℝ) ^ (6 * d)) →
                  (hsNorm (transportedQ U Uinv x Y)) ^ 2 ≤ (R : ℝ) ^ (-p) :=
  lem_4_1_low_energy_probe_proved Fam LR FA QI SF CDL hScreen

theorem proof_prop_4_2_excitation_comparison {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (SF : SpectralFlowFacts)
    (CDL : SamplerFacts d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ (C p₀ : ℝ), 0 < C ∧ ((d + 1 : ℕ) : ℝ) < p₀ ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
                ∀ (Y : TensorOp m d q Λ),
                  ∑ c : Fin m, ∑ x ∈ Λ,
                    (hsNorm (embedCopySuperOp c (transportedQ U Uinv x) Y)) ^ 2 ≤
                    C * tensorDirichlet (m := m) D Y) ∧
        (∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y) :=
  prop_4_2_excitation_comparison_from_lem_3_2_and_lem_4_1 Fam LR FA QI SF CDL hScreen
    (proof_lem_3_2_local_infinitesimal_lift Fam LR FA QI SF CDL hScreen)
    (proof_lem_4_1_low_energy_probe Fam LR FA QI SF CDL hScreen)

/-- Unconditional discharge of the wider all-exponents (`∀ p₀ > d + 1`) Proposition 4.2 Part (2)
from `proof_thm_3_3_first_transport_unitary` and `proof_lem_4_1_low_energy_probe`. -/
theorem proof_prop_4_2_all_large_exponents {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (LR : PropagationFacts d q r₀ J) (FA : HyperbolicFourierFacts)
    (QI : MatrixInequalityFacts d q) (SF : SpectralFlowFacts)
    (CDL : SamplerFacts d q r₀ J) (hScreen : HasExpScreening Fam) :
    ∀ (p₀ : ℝ), ((d + 1 : ℕ) : ℝ) < p₀ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (m : ℕ), 1 ≤ m →
          ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
            ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
              let D := partialInsertionHam I Λ y s
              ∀ (ι : Type) [MeasurableSpace ι] (μ : MeasureTheory.Measure ι)
                (copy : ι → Fin m) (center : ι → Site d)
                (T : ι → SuperOp d q Λ) (Msq : ℝ),
                0 ≤ Msq →
                (∀ l, center l ∈ Λ ∧ T l (gibbsPurif D) = 0) →
                (∀ (c : Fin m) (x : Site d), x ∈ Λ →
                  MeasurableSet { l : ι | copy l = c ∧ center l = x } ∧
                  MeasureTheory.IntegrableOn
                    (fun l => (quasilocalNorm p₀ x (T l)) ^ 2)
                    { l : ι | copy l = c ∧ center l = x } μ ∧
                  ∫ l in { l : ι | copy l = c ∧ center l = x },
                    (quasilocalNorm p₀ x (T l)) ^ 2 ∂μ ≤ Msq) →
                ∀ (Y : TensorOp m d q Λ),
                  MeasureTheory.Integrable
                    (fun l => (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2) μ →
                  ∫ l, (hsNorm (embedCopySuperOp (copy l) (T l) Y)) ^ 2 ∂μ ≤
                    C * Msq * tensorDirichlet (m := m) D Y :=
  prop_4_2_all_large_exponents Fam LR FA CDL
    (proof_thm_3_3_first_transport_unitary Fam LR FA QI SF CDL hScreen)
    (proof_lem_4_1_low_energy_probe Fam LR FA QI SF CDL hScreen)

theorem proof_lem_6_2_terminal_sector_entropy {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (QI : MatrixInequalityFacts d q) (hScreen : HasExpScreening Fam) :
    ∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (S : Finset (Site d)), S ⊆ Λ → ∀ (V : Op d q Λ),
                V.IsHermitian → hsNorm V = 1 →
                (∀ i ∈ S, transportedQ U Uinv i V = V) →
                (∀ i ∈ Λ \ S, transportedP U Uinv i V = V) →
                homEnt (gibbsState D) V ≤
                  C * (S.card : ℝ) * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k :=
  lem_6_2_terminal_sector_entropy_proved Fam QI hScreen

theorem proof_prop_6_3_preliminary_polylog_lsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts) (LR : PropagationFacts d q r₀ J)
    (FA : HyperbolicFourierFacts) (QI : MatrixInequalityFacts d q)
    (SF : SpectralFlowFacts) (CDL : SamplerFacts d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    (∀ (C_u c_u θ_u : ℝ), 0 < C_u → 0 < c_u → 0 < θ_u → θ_u ≤ 1 →
      ∃ C k : ℝ, 0 < C ∧ 0 ≤ k ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            ∀ (U Uinv : SuperOp d q Λ), IsFirstTransport D C_u c_u θ_u U Uinv →
              ∀ (Y : Op d q Λ), Y.IsHermitian →
                homEnt (gibbsState D) Y ≤
                  C * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k *
                    (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ∧
                (∑ x ∈ Λ, (hsNorm (transportedQ U Uinv x Y)) ^ 2) ≤
                  C * ckgDirichlet D Y) ∧
    (∃ C' k' : ℝ, 0 < C' ∧ 0 ≤ k' ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          ∀ (Y : Op d q Λ), Y.IsHermitian →
            homEnt (gibbsState D) Y ≤
              C' * (1 + Real.log (2 * (Λ.card : ℝ))) ^ k' * ckgDirichlet D Y) :=
  prop_6_3_preliminary_polylog_lsi_from_inputs Fam RD QI hScreen
    (proof_thm_3_3_first_transport_unitary Fam LR FA QI SF CDL hScreen)
    (prop_4_2_single_copy_from_lem_4_1 Fam LR FA CDL
      (proof_lem_4_1_low_energy_probe Fam LR FA QI SF CDL hScreen))
    (proof_lem_5_1_local_entropy_gradient Fam QI hScreen)

theorem proof_lem_7_1_regional_relaxation_and_poisson {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts) (LR : PropagationFacts d q r₀ J)
    (FA : HyperbolicFourierFacts) (QI : MatrixInequalityFacts d q)
    (SF : SpectralFlowFacts) (CDL : SamplerFacts d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
        ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          let D := partialInsertionHam I Λ y s
          let σ := gibbsState D
          ∀ (x : Site d) (_hx : x ∈ Λ) (r : ℕ) (O : Op d q (ball Λ x r)) (t : ℝ),
            C * (1 + (r : ℝ)) ≤ t →
            let Oe := embedOp (Finset.filter_subset _ _) O
            let centered := Oe - (σ * Oe).trace • (1 : Op d q Λ)
            opNorm (evolveHeis D t centered) ≤ C * Real.exp (-c * Real.sqrt t) * opNorm O) ∧
    (∀ (C_x c_x θ_x : ℝ), 0 < C_x → 0 < c_x → 0 < θ_x → θ_x ≤ 1 →
      ∃ C_p c_p θ_p : ℝ, 0 < C_p ∧ 0 < c_p ∧ 0 < θ_p ∧ θ_p ≤ 1 ∧
        ∀ (I : Interaction d q r₀ J) (Λ : Finset (Site d)), Fam.mem I Λ →
          ∀ (y : Site d), y ∈ Λ → ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
            let D := partialInsertionHam I Λ y s
            let σ := gibbsState D
            ∀ (x : Site d) (_hx : x ∈ Λ) (X : Op d q Λ),
              (σ * X).trace = 0 → opNorm X ≤ C_x →
              (∀ r : ℕ, ∃ Xr : Op d q (ball Λ x r),
                opNorm (X - embedOp (Finset.filter_subset _ _) Xr) ≤
                  C_x * Real.exp (-c_x * (r : ℝ) ^ θ_x)) →
              MeasureTheory.IntegrableOn (fun t : ℝ => evolveHeis D t X) (Set.Ici (0 : ℝ)) ∧
              let P : Op d q Λ := ∫ t in Set.Ici (0 : ℝ), evolveHeis D t X
              opNorm P ≤ C_p ∧
              ∀ R : ℕ, ∃ PR : Op d q (ball Λ x R),
                opNorm (P - embedOp (Finset.filter_subset _ _) PR) ≤
                  C_p * Real.exp (-c_p * (R : ℝ) ^ θ_p)) :=
  lem_7_1_regional_relaxation_and_poisson_from_prop63 Fam LR FA CDL
    (proof_prop_6_3_preliminary_polylog_lsi Fam RD LR FA QI SF CDL hScreen).2

theorem proof_thm_7_2_uniform_tensor_l2_lsi_and_mlsi {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts) (LR : PropagationFacts d q r₀ J)
    (FA : HyperbolicFourierFacts) (QI : MatrixInequalityFacts d q)
    (SF : SpectralFlowFacts) (CDL : SamplerFacts d q r₀ J)
    (hScreen : HasExpScreening Fam) :
    HasUniformTensorL2LSI Fam ∧ HasUniformMLSI Fam :=
  thm_7_2_uniform_tensor_l2_lsi_and_mlsi_from_sec6 Fam RD FA CDL
    (proof_thm_3_3_first_transport_unitary Fam LR FA QI SF CDL hScreen)
    (fun C_u c_u θ_u hCu hcu hθu0 hθu1 =>
      let ⟨C, _, hC, _, h1, _⟩ :=
        proof_prop_4_2_excitation_comparison Fam LR FA QI SF CDL hScreen C_u c_u θ_u hCu hcu hθu0 hθu1
      ⟨C, hC, h1⟩)
    (second_transport_local_generator_exists Fam LR FA CDL
      (proof_lem_7_1_regional_relaxation_and_poisson Fam RD LR FA QI SF CDL hScreen))

theorem proof_thm_1_1_equivalence_and_preparation {d q r₀ : ℕ} {J : ℝ}
    (Fam : SystemFamily d q r₀ J)
    (RD : TraceDerivativeFacts) (LR : PropagationFacts d q r₀ J)
    (FA : HyperbolicFourierFacts) (QI : MatrixInequalityFacts d q)
    (SF : SpectralFlowFacts) (CDL : SamplerFacts d q r₀ J) :
    ((HasExpScreening Fam ↔ HasUniformL2LSI Fam) ∧
     (HasUniformL2LSI Fam ↔ HasUniformTensorL2LSI Fam) ∧
     (HasUniformTensorL2LSI Fam ↔ HasUniformMLSI Fam) ∧
     (HasUniformMLSI Fam ↔ HasLogTraceMixing Fam)) ∧
    (HasExpScreening Fam → HasPolylogPurificationPrep Fam) :=
  thm_1_1_equivalence_and_preparation_from_inputs Fam LR FA QI CDL
    (proof_thm_7_2_uniform_tensor_l2_lsi_and_mlsi Fam RD LR FA QI SF CDL)
    (proof_lem_3_2_local_infinitesimal_lift Fam LR FA QI SF CDL)

end QuantumThermalization
