/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Average

public section

/-!
# Kac's return-time formula

Let `f : α → α` preserve a measure `μ`, and let `A` be a measurable set. The first return time
`n_A x` of a point `x` is the least `n ≥ 1` with `f^[n] x ∈ A`, or `⊤` if there is none.

* For any measure, `∫_A n_A dμ = μ (⋃ₖ f⁻ᵏ A)`, the measure of the points that ever meet `A`. No
  finiteness, conservativity or ergodicity is assumed: because a point that never returns has
  return time `⊤`, no recurrence hypothesis is needed. When `μ A = ∞` both sides
  are `∞`; the content is the case `μ A < ∞`.
* If `μ` is a probability measure, `f` is ergodic and `μ A ≠ 0`, then `∫_A n_A dμ = 1`. So the mean
  return time to `A`, starting in `A`, is `1 / μ A`.

This is Kac's lemma (M. Kac, "On the notion of recurrence in discrete stochastic processes",
Bull. Amer. Math. Soc. 53 (1947), 1002–1010). Integrals and averages are Mathlib's lower Lebesgue
integral `∫⁻` and its average `⨍⁻`, and the return time is cast from `ℕ∞` to `ℝ≥0∞`.
-/

open MeasureTheory
open scoped ENNReal

namespace Kac

open Classical in
/-- The first return time of `x` to `A` under `f`: the least `n ≥ 1` with `f^[n] x ∈ A`, and `⊤`
if there is none (for `x ∉ A`, the first hitting time at a time `n ≥ 1`). It is `ℕ∞`-valued so
that a point that never returns has infinite return time. -/
@[expose] noncomputable def returnTime {α : Type*} (f : α → α) (A : Set α) (x : α) : ℕ∞ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ f^[n] x ∈ A then (Nat.find h : ℕ∞) else ⊤

/-- **Kac's formula, for any measure.** For a measure-preserving map, the integral of the return
time over `A` is the measure of the points that ever meet `A`. -/
theorem lintegral_returnTime {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α}
    {A : Set α} (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  sorry

/-- **Kac's formula.** For an ergodic map of a probability space and `μ A ≠ 0`, the integral of the
return time over `A` is `1`. -/
theorem lintegral_returnTime_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} {A : Set α} [IsProbabilityMeasure μ] (hf : Ergodic f μ) (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = 1 := by
  sorry

/-- **The mean return time to `A` is `1 / μ A`.** For an ergodic map of a probability space and
`μ A ≠ 0`, the average of the return time over `A` is `(μ A)⁻¹`. -/
theorem setLAverage_returnTime {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → α} {A : Set α} [IsProbabilityMeasure μ] (hf : Ergodic f μ) (hA : MeasurableSet A)
    (hA0 : μ A ≠ 0) :
    ⨍⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = (μ A)⁻¹ := by
  sorry

end Kac
