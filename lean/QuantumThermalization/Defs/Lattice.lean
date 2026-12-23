-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic

/-!
# Lattice geometry on `ℤ^d`

Concrete definitions for sites of the `d`-dimensional integer lattice `ℤ^d`,
the `ℓ¹` lattice distance, balls intersected with a finite region `Λ`,
`r`-neighborhoods, set-to-set distances, and residue-class colorings modulo `M`.
-/

@[expose] public section

namespace QuantumThermalization

/-- A site of the `d`-dimensional integer lattice `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Lattice `ℓ¹` distance between two sites in `ℤ^d`. -/
def l1Dist {d : ℕ} (x y : Site d) : ℕ :=
  ∑ i : Fin d, Int.natAbs (x i - y i)

/-- The lattice `ℓ¹` ball of radius `r` around `x` intersected with a finite region `Λ`. -/
def ball {d : ℕ} (Λ : Finset (Site d)) (x : Site d) (r : ℕ) : Finset (Site d) :=
  Λ.filter (fun y => l1Dist x y ≤ r)

/-- The `r`-neighborhood of a subset `S` inside a finite region `Λ`. -/
def nbhd {d : ℕ} (Λ S : Finset (Site d)) (r : ℕ) : Finset (Site d) :=
  Λ.filter (fun y => ∃ x ∈ S, l1Dist x y ≤ r)

/-- Minimum `ℓ¹` distance between two finite site sets (`0` if either set is empty). -/
def setDist {d : ℕ} (X E : Finset (Site d)) : ℕ :=
  match ((X ×ˢ E).image (fun p => l1Dist p.1 p.2)).min with
  | ⊤ => 0
  | (m : ℕ) => m

/-- Coordinate residue class modulo `M` for lattice coloring. -/
def colorKey {d : ℕ} (M : ℕ) (x : Site d) : Fin d → ℤ :=
  fun i => x i % (M : ℤ)

/-- Sites of `Λ` belonging to a given coordinate-residue color class modulo `M`. -/
def colorClass {d : ℕ} (M : ℕ) (c : Fin d → ℤ) (Λ : Finset (Site d)) : Finset (Site d) :=
  Λ.filter (fun x => colorKey M x = c)

/-- Diameter of a finite site set in `ℤ^d` under `ℓ¹` distance (`0` if empty). -/
def diam {d : ℕ} (Z : Finset (Site d)) : ℕ :=
  (Z ×ˢ Z).sup (fun p => l1Dist p.1 p.2)

/-- The union of `B` and all sites within interaction range `r₀` of `B` inside `Λ`
(covering `B⁺`, the union of `B` and supports of all interaction terms meeting `B`). -/
def interactionClosure {d : ℕ} (Λ B : Finset (Site d)) (r₀ : ℕ) : Finset (Site d) :=
  nbhd Λ B r₀

end QuantumThermalization
