import Mathlib.Combinatorics.Derangements.Basic
import Mathlib.Topology.Instances.Real.Lemmas

-- Carrier definitions follow TrureTuring's DerangementRatioNonconvergence.
open scoped Classical
open Filter Topology

/-- Select increasing positions and preserve all relative comparisons. -/
def VatterDerangementLimit.Contains {k n : ℕ}
    (σ : Equiv.Perm (Fin k)) (π : Equiv.Perm (Fin n)) : Prop :=
  ∃ f : Fin k ↪o Fin n, ∀ i j, σ i < σ j ↔ π (f i) < π (f j)

/-- A permutation class is a family of slices closed under taking patterns. -/
structure VatterDerangementLimit.PermClass where
  mem : (n : ℕ) → Set (Equiv.Perm (Fin n))
  downset : ∀ k n σ π, π ∈ mem n → VatterDerangementLimit.Contains σ π → σ ∈ mem k

/-- The real proportion of fixed-point-free members of a length slice. -/
noncomputable def VatterDerangementLimit.ratio (C : VatterDerangementLimit.PermClass)
    (n : ℕ) : ℝ :=
  (Fintype.card {π : C.mem n // π.val ∈ derangements (Fin n)} : ℝ) /
    Fintype.card (C.mem n)

/-- Nonempty slices at every length represent the paper's infinite classes. -/
def VatterDerangementLimit.Attained (l : ℝ) : Prop :=
  ∃ C : VatterDerangementLimit.PermClass, (∀ n, (C.mem n).Nonempty) ∧
    Tendsto (VatterDerangementLimit.ratio C) atTop (nhds l)

/-- Vatter's affirmative largest-limit proposition, arXiv:2602.16355v4, §4, p. 18. -/
def wishpool_target_prop : Prop :=
  ∃ L : ℝ, L < 1 ∧ VatterDerangementLimit.Attained L ∧
    ∀ l : ℝ, l < 1 → VatterDerangementLimit.Attained l → l ≤ L
