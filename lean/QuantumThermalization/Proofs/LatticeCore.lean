-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import QuantumThermalization.Defs.Lattice
public import QuantumThermalization.Defs.CoreTypes
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators

/-!
# Pure-Mathlib Engine 1: Lattice geometry, balls, residue coloring, and decay sums

Unconditional proofs on `ℤ^d` of:
- `l1Dist` metric properties (`self`, `comm`, `triangle`, `eq_zero_iff`);
- `setDist` minimum characterization;
- ball volume bound `|B_x(r)| ≤ (2r + 1)^d` and neighborhood bound `|S_r| ≤ |S|(2r + 1)^d`;
- coordinate-residue coloring separation `≥ M` and class count `≤ M^d`;
- uniform lattice decay sum `∑_{x ∈ Λ} (1 + l1Dist x y)^{-(d + 2)} ≤ 2^{d + 1}`.
-/

namespace QuantumThermalization

private lemma l1Dist_self {d : ℕ} (x : Site d) : l1Dist x x = 0 := by
  simp [l1Dist]

private lemma l1Dist_comm {d : ℕ} (x y : Site d) : l1Dist x y = l1Dist y x := by
  unfold l1Dist
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.natAbs_neg, neg_sub]

private lemma l1Dist_triangle {d : ℕ} (x y z : Site d) :
    l1Dist x z ≤ l1Dist x y + l1Dist y z := by
  unfold l1Dist
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact Int.natAbs_add_le (x i - y i) (y i - z i)

private lemma l1Dist_eq_zero_iff {d : ℕ} (x y : Site d) :
    l1Dist x y = 0 ↔ x = y := by
  constructor
  · intro h
    funext i
    have hi : (x i - y i).natAbs = 0 := by
      have h0 := (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
      exact h0
    exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp hi)
  · intro h
    subst h
    exact l1Dist_self x

private lemma setDist_spec {d : ℕ} (X E : Finset (Site d))
    (hX : X.Nonempty) (hE : E.Nonempty) :
    (∀ x ∈ X, ∀ e ∈ E, setDist X E ≤ l1Dist x e) ∧
    (∃ x ∈ X, ∃ e ∈ E, l1Dist x e = setDist X E) := by
  let S := (X ×ˢ E).image (fun p => l1Dist p.1 p.2)
  have hS : S.Nonempty := (hX.product hE).image _
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hS
  have hsd : setDist X E = m := by
    unfold setDist
    change (match S.min with | ⊤ => 0 | (k : ℕ) => k) = m
    rw [hm]
  rw [hsd]
  constructor
  · intro x hx e he
    have hmem : l1Dist x e ∈ S :=
      Finset.mem_image.mpr ⟨(x, e), Finset.mem_product.mpr ⟨hx, he⟩, rfl⟩
    exact Finset.min_le_of_eq hmem hm
  · have hm_mem : m ∈ S := Finset.mem_of_min hm
    obtain ⟨⟨x, e⟩, hxe, heq⟩ := Finset.mem_image.mp hm_mem
    obtain ⟨hx, he⟩ := Finset.mem_product.mp hxe
    exact ⟨x, hx, e, he, heq⟩

private lemma card_ball_le {d : ℕ} (Λ : Finset (Site d)) (x : Site d) (r : ℕ) :
    (ball Λ x r).card ≤ (2 * r + 1) ^ d := by
  let box : Finset (Site d) :=
    Fintype.piFinset (fun i : Fin d => Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ)))
  have hsub : ball Λ x r ⊆ box := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    have hle : l1Dist x y ≤ r := (Finset.mem_filter.mp hy).2
    have hi : (x i - y i).natAbs ≤ r :=
      le_trans (Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) hle
    have habs : |x i - y i| ≤ (r : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact Int.ofNat_le.mpr hi
    have h1 := abs_le.mp habs
    rw [Finset.mem_Icc]
    constructor <;> omega
  calc (ball Λ x r).card
      ≤ box.card := Finset.card_le_card hsub
    _ = ∏ i : Fin d, (Finset.Icc (x i - (r : ℤ)) (x i + (r : ℤ))).card :=
        Fintype.card_piFinset _
    _ = ∏ _i : Fin d, (2 * r + 1) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Int.card_Icc]
        omega
    _ = (2 * r + 1) ^ d := by
        simp [Finset.prod_const, Fintype.card_fin]

private lemma card_nbhd_le {d : ℕ} (Λ S : Finset (Site d)) (r : ℕ) :
    (nbhd Λ S r).card ≤ S.card * (2 * r + 1) ^ d := by
  have hsub : nbhd Λ S r ⊆ S.biUnion (fun x => ball Λ x r) := by
    intro y hy
    obtain ⟨hyΛ, x, hxS, hxy⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨hyΛ, hxy⟩⟩
  calc (nbhd Λ S r).card
      ≤ (S.biUnion (fun x => ball Λ x r)).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ S, (ball Λ x r).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, (2 * r + 1) ^ d := Finset.sum_le_sum (fun x _ => card_ball_le Λ x r)
    _ = S.card * (2 * r + 1) ^ d := by simp [Finset.sum_const, smul_eq_mul]

private lemma colorKey_separation {d M : ℕ} (x y : Site d)
    (hne : x ≠ y) (hcol : colorKey M x = colorKey M y) : M ≤ l1Dist x y := by
  have hex : ∃ i : Fin d, x i ≠ y i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨i, hi⟩ := hex
  have hmod : x i % (M : ℤ) = y i % (M : ℤ) := congrFun hcol i
  have hdvd : (M : ℤ) ∣ (x i - y i) := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
  have hnz : x i - y i ≠ 0 := sub_ne_zero.mpr hi
  have hnat : M ∣ (x i - y i).natAbs := Int.ofNat_dvd_left.mp hdvd
  have hpos : 0 < (x i - y i).natAbs := Int.natAbs_pos.mpr hnz
  have hle : M ≤ (x i - y i).natAbs := Nat.le_of_dvd hpos hnat
  exact le_trans hle (Finset.single_le_sum (f := fun j => (x j - y j).natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private lemma card_colorKey_image_le {d M : ℕ} (hM : 0 < M) (Λ : Finset (Site d)) :
    (Λ.image (colorKey M)).card ≤ M ^ d := by
  let target : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d => Finset.Ico (0 : ℤ) (M : ℤ))
  have hsub : Λ.image (colorKey M) ⊆ target := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hc
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Ico]
    have hMpos : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
    exact ⟨Int.emod_nonneg (x i) (ne_of_gt hMpos), Int.emod_lt_of_pos (x i) hMpos⟩
  calc (Λ.image (colorKey M)).card
      ≤ target.card := Finset.card_le_card hsub
    _ = ∏ _i : Fin d, (Finset.Ico (0 : ℤ) (M : ℤ)).card := Fintype.card_piFinset _
    _ = ∏ _i : Fin d, M := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Int.card_Ico]
        omega
    _ = M ^ d := by simp [Finset.prod_const, Fintype.card_fin]

private lemma inv_sq_sum_le_two (N : ℕ) :
    ∑ r ∈ Finset.range N, (((r : ℝ) + 1) ^ 2)⁻¹ ≤ 2 := by
  cases N with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, one_pow, inv_one, Nat.cast_add, Nat.cast_one]
    suffices h : ∑ k ∈ Finset.range m, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 by linarith
    have htele : ∀ n : ℕ,
        ∑ k ∈ Finset.range n, (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ 1 - ((n : ℝ) + 1)⁻¹ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have hstep : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ := by
          have hdiff : ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 2)⁻¹ =
              (((k : ℝ) + 1) * ((k : ℝ) + 2))⁻¹ := by
            field_simp
            ring
          rw [hdiff]
          apply inv_anti₀ (mul_pos hk1 hk2)
          nlinarith
        push_cast
        have hstep' : (((k : ℝ) + 1 + 1) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - ((k : ℝ) + 1 + 1)⁻¹ := by
          convert hstep using 2; ring
        linarith
    have h1 := htele m
    have hpos : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    linarith

private lemma lattice_decay_sum_bound (d : ℕ) :
    ∃ S_lat : ℝ, 0 < S_lat ∧
      ∀ (Λ : Finset (Site d)) (y : Site d),
        ∑ x ∈ Λ, (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ S_lat := by
  refine ⟨(2 : ℝ) ^ (d + 1), by positivity, ?_⟩
  intro Λ y
  let Rmax := Λ.sup (fun x => l1Dist x y)
  have hpart :
      ∑ x ∈ Λ, (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) =
        ∑ r ∈ Finset.range (Rmax + 1),
          ∑ x ∈ Λ.filter (fun x => l1Dist x y = r),
            (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => l1Dist x y)
      (t := Finset.range (Rmax + 1))]
    intro x hx
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun x => l1Dist x y) hx)
  rw [hpart]
  have hshell : ∀ r ∈ Finset.range (Rmax + 1),
      ∑ x ∈ Λ.filter (fun x => l1Dist x y = r),
        (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ d * (((r : ℝ) + 1) ^ 2)⁻¹ := by
    intro r _
    have hconst :
        ∑ x ∈ Λ.filter (fun x => l1Dist x y = r),
          (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) =
        ((Λ.filter (fun x => l1Dist x y = r)).card : ℝ) *
          (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by
      trans (∑ _x ∈ Λ.filter (fun x => l1Dist x y = r),
          (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)))
      · apply Finset.sum_congr rfl
        intro x hx
        rw [(Finset.mem_filter.mp hx).2]
      · simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub : Λ.filter (fun x => l1Dist x y = r) ⊆ ball Λ y r := by
      intro x hx
      obtain ⟨hxΛ, hxr⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨hxΛ, ?_⟩
      rw [l1Dist_comm, hxr]
    have hcard : ((Λ.filter (fun x => l1Dist x y = r)).card : ℝ) ≤
        ((2 * r + 1 : ℕ) : ℝ) ^ d := by
      have hc : (Λ.filter (fun x => l1Dist x y = r)).card ≤ (2 * r + 1) ^ d :=
        le_trans (Finset.card_le_card hsub) (card_ball_le Λ y r)
      exact_mod_cast hc
    have h2r : ((2 * r + 1 : ℕ) : ℝ) ^ d ≤ (2 : ℝ) ^ d * ((r : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    have hrpos : (0 : ℝ) < 1 + (r : ℝ) := by positivity
    have hpow : (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) =
        ((1 + (r : ℝ)) ^ (d + 2))⁻¹ := by
      rw [Real.rpow_neg hrpos.le, Real.rpow_natCast]
    have hnonneg : 0 ≤ (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) := by positivity
    calc ((Λ.filter (fun x => l1Dist x y = r)).card : ℝ) *
          (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))
        ≤ ((2 * r + 1 : ℕ) : ℝ) ^ d * (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard hnonneg
      _ ≤ ((2 : ℝ) ^ d * ((r : ℝ) + 1) ^ d) * (1 + (r : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h2r hnonneg
      _ = (2 : ℝ) ^ d * (((r : ℝ) + 1) ^ 2)⁻¹ := by
          rw [hpow]
          have h1r : 1 + (r : ℝ) = (r : ℝ) + 1 := add_comm 1 (r : ℝ)
          rw [h1r, pow_add]
          field_simp
  calc ∑ r ∈ Finset.range (Rmax + 1),
        ∑ x ∈ Λ.filter (fun x => l1Dist x y = r),
          (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ))
      ≤ ∑ r ∈ Finset.range (Rmax + 1), (2 : ℝ) ^ d * (((r : ℝ) + 1) ^ 2)⁻¹ :=
        Finset.sum_le_sum hshell
    _ = (2 : ℝ) ^ d * ∑ r ∈ Finset.range (Rmax + 1), (((r : ℝ) + 1) ^ 2)⁻¹ := by
        rw [← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ d * 2 :=
        mul_le_mul_of_nonneg_left (inv_sq_sum_le_two (Rmax + 1)) (by positivity)
    _ = (2 : ℝ) ^ (d + 1) := by rw [pow_succ]

public theorem proof_core_lattice_and_coloring :
    (∀ (d : ℕ) (x y z : Site d),
      l1Dist x x = 0 ∧ l1Dist x y = l1Dist y x ∧
      l1Dist x z ≤ l1Dist x y + l1Dist y z ∧ (l1Dist x y = 0 ↔ x = y)) ∧
    (∀ (d : ℕ) (X E : Finset (Site d)), X.Nonempty → E.Nonempty →
      (∀ x ∈ X, ∀ e ∈ E, setDist X E ≤ l1Dist x e) ∧
      (∃ x ∈ X, ∃ e ∈ E, l1Dist x e = setDist X E)) ∧
    (∀ (d : ℕ) (Λ : Finset (Site d)) (x : Site d) (r : ℕ),
      (ball Λ x r).card ≤ (2 * r + 1) ^ d) ∧
    (∀ (d : ℕ) (Λ S : Finset (Site d)) (r : ℕ),
      (nbhd Λ S r).card ≤ S.card * (2 * r + 1) ^ d) ∧
    (∀ (d M : ℕ), 0 < M →
      (∀ (x y : Site d), x ≠ y → colorKey M x = colorKey M y → M ≤ l1Dist x y) ∧
      (∀ (Λ : Finset (Site d)), (Λ.image (colorKey M)).card ≤ M ^ d)) ∧
    (∀ (d : ℕ), ∃ S_lat : ℝ, 0 < S_lat ∧
      ∀ (Λ : Finset (Site d)) (y : Site d),
        ∑ x ∈ Λ, (1 + (l1Dist x y : ℝ)) ^ (-((d + 2 : ℕ) : ℝ)) ≤ S_lat) :=
  ⟨fun _ x y z => ⟨l1Dist_self x, l1Dist_comm x y, l1Dist_triangle x y z, l1Dist_eq_zero_iff x y⟩,
   fun _ X E hX hE => setDist_spec X E hX hE,
   fun _ Λ x r => card_ball_le Λ x r,
   fun _ Λ S r => card_nbhd_le Λ S r,
   fun _ _ hM => ⟨colorKey_separation, card_colorKey_image_le hM⟩,
   lattice_decay_sum_bound⟩

end QuantumThermalization
