/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Kac.Defs
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Kac's return-time formula

Let `f` preserve a measure `μ` and let `A` be measurable. Write `n_A x` for the first return time
of `x` to `A` (`Kac.returnTime`). Then

* `lintegral_returnTime`: `∫⁻ x in A, n_A x ∂μ = μ (⋃ k, f^[k] ⁻¹' A)`, for **any** measure: no
  finiteness, no conservativity, no ergodicity;
* `lintegral_returnTime_of_isFiniteMeasure`: the same for a finite measure, by a second proof
  (a special case, kept for its proof; not one of the compared statements);
* `lintegral_returnTime_eq_one`: on a probability space, if `f` is ergodic and `μ A ≠ 0`, the
  integral is `1`;
* `setLAverage_returnTime`: so the mean return time to `A`, starting in `A`, is `(μ A)⁻¹`.

This is Kac's lemma (M. Kac, *Bull. Amer. Math. Soc.* 53 (1947)).

## Why no conservativity is needed

The return time is `ℕ∞`-valued, with `⊤` for a point that never returns. A natural-number return
time needs a junk value there, and then the formula needs those points to be null, which is what
conservativity (Poincaré recurrence) gives. With `⊤` the formula holds as it stands. For example,
for the shift `x ↦ x + 1` on `ℤ` with counting measure and `A = {0}`, both sides are `∞`.

## Two proofs, both by preimages

The usual textbook proof, for an invertible map, builds the Kakutani skyscraper over `A`: it needs
the images `f^k(Aₙ)` of the return-time pieces to be disjoint and to cover the swept-out set up to
null sets. Both proofs here use only preimages, where measure preservation
applies directly. Write `notYet f A n` for the points whose iterates at times `0, …, n-1` all miss
`A`, and `firstHit f A n` for the points that first meet `A` at time `n`.

**General measure** (`tsum_measure_lt_returnTime`). The sets `firstHit n` partition the points that
ever meet `A`, and `μ (firstHit n) = μ {x ∈ A : n < n_A x}` for every `n` when `μ A < ∞`. Both
sides start at `μ A` and lose the same set, the points of `A` that return at time `n + 1`, at each
step (`measure_firstHit_eq`). If `μ A = ∞` both sides of Kac's formula are `∞`.

**Finite measure** (`tsum_measure_lt_returnTime_of_isFiniteMeasure`). One identity,
`μ (notYet n) = μ (A ∩ f ⁻¹' notYet n) + μ (notYet (n + 1))`, telescopes to
`∑_{n<N} μ (A ∩ f ⁻¹' notYet n) + μ (notYet N) = μ univ`, and the tail tends to the measure of the
points that never meet `A`.

In both, `inter_lt_returnTime` identifies `A ∩ f ⁻¹' notYet n` with `{x ∈ A : n < n_A x}`, and the
integral form is the tail-sum formula `k = ∑ₙ [n < k]` on `ℕ∞`. The step from one time to the
next is the same identity Gouëzel uses in Isabelle's `Ergodic_Theory` (AFP, 2015).

## What is classical and what is not

For `μ A < ∞` without ergodicity the formula is the classical non-ergodic Kac identity
(Báez-Duarte, 1964, for invertible maps of a finite measure space; Gouëzel's AFP theorem for
conservative maps in a σ-finite setting, with a natural-valued return time and an induced-function
generalisation that is not done here). For `μ A = ∞` both sides are `∞`. What this file adds is
the single statement with no finiteness, σ-finiteness or conservativity hypothesis, obtained by
letting the return time be `⊤`.
-/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace Kac

section Sets

variable {α : Type*} {f : α → α} {A : Set α}

/-! ### The points that have not met `A` yet -/

/-- The points whose iterates at times `0, …, n-1` all miss `A`. Defined by recursion, because the
recursion is the identity the proof turns on. -/
def notYet (f : α → α) (A : Set α) : ℕ → Set α
  | 0 => univ
  | n + 1 => Aᶜ ∩ f ⁻¹' notYet f A n

@[simp] lemma notYet_zero : notYet f A 0 = univ := rfl

@[simp] lemma notYet_succ (n : ℕ) : notYet f A (n + 1) = Aᶜ ∩ f ⁻¹' notYet f A n := rfl

lemma mem_notYet_iff (n : ℕ) (x : α) : x ∈ notYet f A n ↔ ∀ k < n, f^[k] x ∉ A := by
  induction n generalizing x with
  | zero => simp
  | succ j ih =>
    simp only [notYet_succ, mem_inter_iff, mem_compl_iff, mem_preimage]
    constructor
    · rintro ⟨hx0, hxs⟩ k hk
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · simpa using hx0
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Function.iterate_succ_apply]
        exact (ih (f x)).mp hxs k' (by omega)
    · intro h
      refine ⟨by simpa using h 0 (by omega), (ih (f x)).mpr (fun k hk => ?_)⟩
      have := h (k + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this

lemma antitone_notYet : Antitone (notYet f A) := by
  intro m n hmn x hx
  rw [mem_notYet_iff] at hx ⊢
  exact fun k hk => hx k (by omega)

/-- The points that never meet `A` are the complement of the points that meet it at some time. -/
lemma iInter_notYet : ⋂ n, notYet f A n = (⋃ k : ℕ, f^[k] ⁻¹' A)ᶜ := by
  ext x
  simp only [mem_iInter, mem_compl_iff, mem_iUnion, mem_preimage, not_exists]
  constructor
  · intro h k hk
    exact (mem_notYet_iff (k + 1) x).mp (h (k + 1)) k (by omega) hk
  · intro h n
    exact (mem_notYet_iff n x).mpr (fun k _ => h k)

/-! ### The bridge to the return time -/

/-- Starting anywhere, the first return time exceeds `n` exactly when the iterates of `x` at times
`1, …, n` all miss `A`, that is, when `f x ∈ notYet f A n`. -/
lemma lt_returnTime_iff (n : ℕ) (x : α) :
    (n : ℕ∞) < returnTime f A x ↔ f x ∈ notYet f A n := by
  classical
  rw [mem_notYet_iff]
  simp only [returnTime]
  split_ifs with h
  · rw [Nat.cast_lt, Nat.lt_find_iff]
    constructor
    · intro hlt k hk
      have h2 := hlt (k + 1) (by omega)
      rw [not_and] at h2
      have h3 := h2 (by omega)
      rwa [Function.iterate_succ_apply] at h3
    · intro hall m hm
      rw [not_and]
      intro _
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      exact hall m' (by omega)
  · push Not at h
    constructor
    · intro _ k hk
      have h2 := h (k + 1) (by omega)
      rwa [Function.iterate_succ_apply] at h2
    · intro _
      simp

lemma setOf_lt_returnTime (n : ℕ) :
    {x | (n : ℕ∞) < returnTime f A x} = f ⁻¹' notYet f A n := by
  ext x
  simp only [mem_ofPred_eq, mem_preimage, lt_returnTime_iff]

lemma inter_lt_returnTime (n : ℕ) :
    A ∩ {x | (n : ℕ∞) < returnTime f A x} = A ∩ f ⁻¹' notYet f A n := by
  rw [setOf_lt_returnTime]

/-- The tail-sum formula on `ℕ∞`: `k = ∑ₙ [n < k]`, including `k = ⊤`. -/
lemma toENNReal_eq_tsum (k : ℕ∞) :
    (k : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < k then 1 else 0 := by
  induction k using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ite_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe m =>
    rw [ENat.toENNReal_coe, tsum_eq_sum (s := Finset.range m)]
    · rw [Finset.sum_congr rfl fun (n : ℕ) (hn : n ∈ Finset.range m) =>
        (show (if (n : ℕ∞) < (m : ℕ∞) then (1 : ℝ≥0∞) else 0) = 1 by
          simp [Finset.mem_range.mp hn])]
      simp
    · intro n hn
      simp only [Finset.mem_range, not_lt] at hn
      simp [hn]

/-! ### The points that first meet `A` at time `n` -/

/-- The points that first meet `A` at time `n`: their iterates at times `0, …, n-1` miss `A`, and
the iterate at time `n` is in `A`. -/
def firstHit (f : α → α) (A : Set α) (n : ℕ) : Set α :=
  notYet f A n ∩ f^[n] ⁻¹' A

lemma notYet_succ' (n : ℕ) : notYet f A (n + 1) = notYet f A n ∩ (f^[n] ⁻¹' A)ᶜ := by
  ext x
  simp only [mem_inter_iff, mem_compl_iff, mem_preimage, mem_notYet_iff]
  constructor
  · intro h
    exact ⟨fun k hk => h k (by omega), h n (by omega)⟩
  · rintro ⟨h, hn⟩ k hk
    rcases Nat.lt_or_ge k n with hkn | hkn
    · exact h k hkn
    · obtain rfl : k = n := by omega
      exact hn

lemma notYet_eq_union (n : ℕ) : notYet f A n = firstHit f A n ∪ notYet f A (n + 1) := by
  rw [notYet_succ', firstHit, ← inter_union_distrib_left, union_compl_self, inter_univ]

lemma disjoint_firstHit_notYet_succ (n : ℕ) : Disjoint (firstHit f A n) (notYet f A (n + 1)) := by
  rw [notYet_succ']
  exact Set.disjoint_left.mpr fun x hx hx' => hx'.2 hx.2

lemma firstHit_zero : firstHit f A 0 = A := by
  simp [firstHit]

lemma firstHit_succ (n : ℕ) : firstHit f A (n + 1) = Aᶜ ∩ f ⁻¹' firstHit f A n := by
  ext x
  simp only [firstHit, notYet_succ, mem_inter_iff, mem_preimage, Function.iterate_succ_apply]
  tauto

lemma pairwise_disjoint_firstHit :
    Pairwise fun m n : ℕ => Disjoint (firstHit f A m) (firstHit f A n) := by
  intro m n hmn
  rcases Nat.lt_or_gt_of_ne hmn with h | h
  · exact Set.disjoint_left.mpr fun x hm hn => (mem_notYet_iff n x).mp hn.1 m h hm.2
  · exact Set.disjoint_left.mpr fun x hm hn => (mem_notYet_iff m x).mp hm.1 n h hn.2

/-- The sets `firstHit n` cover exactly the points that ever meet `A`. -/
lemma iUnion_firstHit : ⋃ n, firstHit f A n = ⋃ k : ℕ, f^[k] ⁻¹' A := by
  classical
  ext x
  simp only [mem_iUnion, firstHit, mem_inter_iff, mem_preimage]
  constructor
  · rintro ⟨n, -, hn⟩
    exact ⟨n, hn⟩
  · intro h
    exact ⟨Nat.find h, (mem_notYet_iff _ x).mpr fun k hk => Nat.find_min h hk, Nat.find_spec h⟩

end Sets

/-! The variables are declared in the order the Challenge states them, so that the elaborated
statements match `Challenge.lean` exactly. -/

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → α} {A : Set α}

lemma measurableSet_notYet (hf : Measurable f) (hA : MeasurableSet A) :
    ∀ n, MeasurableSet (notYet f A n)
  | 0 => MeasurableSet.univ
  | n + 1 => hA.compl.inter (hf (measurableSet_notYet hf hA n))

/-- The points that ever meet `A` form a measurable set. -/
lemma measurableSet_iUnion_preimage_iterate (hf : Measurable f) (hA : MeasurableSet A) :
    MeasurableSet (⋃ k : ℕ, f^[k] ⁻¹' A) :=
  MeasurableSet.iUnion fun k => hf.iterate k hA

/-! ### The one identity, and the telescope -/

/-- The preimage of `notYet n` splits into the points of `A` that have not returned within `n`
steps, and `notYet (n+1)`; measure preservation identifies its measure with `μ (notYet n)`. -/
lemma measure_notYet_succ (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) (n : ℕ) :
    μ (notYet f A n) = μ (A ∩ f ⁻¹' notYet f A n) + μ (notYet f A (n + 1)) := by
  have hmeas := measurableSet_notYet hf.measurable hA n
  have hsplit : f ⁻¹' notYet f A n
      = (A ∩ f ⁻¹' notYet f A n) ∪ (Aᶜ ∩ f ⁻¹' notYet f A n) := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  have hdisj : Disjoint (A ∩ f ⁻¹' notYet f A n) (Aᶜ ∩ f ⁻¹' notYet f A n) :=
    Set.disjoint_left.mpr (fun x hx hx' => hx'.1 hx.1)
  calc μ (notYet f A n) = μ (f ⁻¹' notYet f A n) :=
        (hf.measure_preimage hmeas.nullMeasurableSet).symm
    _ = μ ((A ∩ f ⁻¹' notYet f A n) ∪ (Aᶜ ∩ f ⁻¹' notYet f A n)) := by rw [← hsplit]
    _ = μ (A ∩ f ⁻¹' notYet f A n) + μ (Aᶜ ∩ f ⁻¹' notYet f A n) :=
        measure_union hdisj (hA.compl.inter (hf.measurable hmeas))
    _ = μ (A ∩ f ⁻¹' notYet f A n) + μ (notYet f A (n + 1)) := by rw [notYet_succ]

/-- The telescoped partial sums. The sum is the integral over `A` of the return time truncated at
`N`, `∫ x in A, min (n_A x) N`; adding the measure of the points that miss `A` at times
`0, …, N-1` gives everything. -/
lemma sum_measure_inter_notYet (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) (N : ℕ) :
    ∑ n ∈ Finset.range N, μ (A ∩ f ⁻¹' notYet f A n) + μ (notYet f A N) = μ univ := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc, ← measure_notYet_succ hf hA k]
    exact ih

/-! ### The integral is the series -/

/-- The integral of the return time over `A` is the series `∑ₙ μ {x ∈ A : n < n_A x}`, for any
measure: the tail-sum formula, integrated. -/
lemma lintegral_returnTime_eq_tsum (hf : Measurable f) (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ
      = ∑' n : ℕ, μ (A ∩ {x | (n : ℕ∞) < returnTime f A x}) := by
  have hmeas : ∀ n : ℕ, MeasurableSet {x | (n : ℕ∞) < returnTime f A x} := fun n => by
    rw [setOf_lt_returnTime]
    exact hf (measurableSet_notYet hf hA n)
  calc ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ
      = ∫⁻ x in A, ∑' n : ℕ, {x | (n : ℕ∞) < returnTime f A x}.indicator 1 x ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [toENNReal_eq_tsum]
        congr 1
        funext n
        simp [Set.indicator_apply]
    _ = ∑' n : ℕ, ∫⁻ x in A, {x | (n : ℕ∞) < returnTime f A x}.indicator 1 x ∂μ :=
        lintegral_tsum fun n => (measurable_one.indicator (hmeas n)).aemeasurable
    _ = ∑' n : ℕ, μ (A ∩ {x | (n : ℕ∞) < returnTime f A x}) := by
        congr 1
        funext n
        rw [lintegral_indicator_one (hmeas n), Measure.restrict_apply (hmeas n), inter_comm]

/-! ### Kac's formula for any measure -/

/-- **The key step.** If `μ A < ∞`, the points that first meet `A` at time `n` have the same measure
as the points of `A` that have not returned within `n` steps. Both start at `μ A`, and each step
removes the points of `A` that return at time `n + 1`. -/
lemma measure_firstHit_eq (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) (hAfin : μ A ≠ ∞)
    (n : ℕ) : μ (firstHit f A n) = μ (A ∩ f ⁻¹' notYet f A n) := by
  have hfm := hf.measurable
  have hE : ∀ k, MeasurableSet (firstHit f A k) := fun k =>
    (measurableSet_notYet hfm hA k).inter (hfm.iterate k hA)
  induction n with
  | zero => simp [firstHit]
  | succ n ih =>
    -- the preimage of `firstHit n` splits into the points of `A` returning at time `n + 1`, and
    -- `firstHit (n + 1)`
    have h1 : μ (firstHit f A n)
        = μ (A ∩ f ⁻¹' firstHit f A n) + μ (firstHit f A (n + 1)) := by
      rw [firstHit_succ, ← hf.measure_preimage (hE n).nullMeasurableSet]
      have hsplit : f ⁻¹' firstHit f A n
          = (A ∩ f ⁻¹' firstHit f A n) ∪ (Aᶜ ∩ f ⁻¹' firstHit f A n) := by
        rw [← union_inter_distrib_right, union_compl_self, univ_inter]
      conv_lhs => rw [hsplit]
      exact measure_union (Set.disjoint_left.mpr fun x hx hx' => hx'.1 hx.1)
        (hA.compl.inter (hfm (hE n)))
    -- the points of `A` not returned within `n` steps lose the same set
    have h2 : μ (A ∩ f ⁻¹' notYet f A n)
        = μ (A ∩ f ⁻¹' firstHit f A n) + μ (A ∩ f ⁻¹' notYet f A (n + 1)) := by
      conv_lhs => rw [notYet_eq_union n, preimage_union, inter_union_distrib_left]
      exact measure_union
        (((disjoint_firstHit_notYet_succ n).preimage f).mono inter_subset_right
          inter_subset_right)
        (hA.inter (hfm (measurableSet_notYet hfm hA (n + 1))))
    have hfin : μ (A ∩ f ⁻¹' firstHit f A n) ≠ ∞ :=
      ne_top_of_le_ne_top hAfin (measure_mono inter_subset_left)
    rw [ih, h2] at h1
    exact ((add_right_inj_of_ne_top hfin).mp h1).symm

/-- **Kac's formula as a series, for any measure.** For any measure-preserving map,
`∑ₙ μ {x ∈ A : n < n_A x} = μ (⋃ k, f^[k] ⁻¹' A)`. -/
theorem tsum_measure_lt_returnTime (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) :
    ∑' n : ℕ, μ (A ∩ {x | (n : ℕ∞) < returnTime f A x}) = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  simp only [inter_lt_returnTime]
  by_cases hAfin : μ A = ∞
  · -- both sides are infinite
    have hsub : A ⊆ ⋃ k : ℕ, f^[k] ⁻¹' A := fun x hx => mem_iUnion.mpr ⟨0, by simpa using hx⟩
    have hU : μ (⋃ k : ℕ, f^[k] ⁻¹' A) = ∞ := top_unique (hAfin ▸ measure_mono hsub)
    have hS : ∑' n : ℕ, μ (A ∩ f ⁻¹' notYet f A n) = ∞ :=
      top_unique (le_trans (by simp [hAfin]) (ENNReal.le_tsum 0))
    rw [hU, hS]
  · rw [← iUnion_firstHit, measure_iUnion pairwise_disjoint_firstHit fun k =>
      (measurableSet_notYet hf.measurable hA k).inter (hf.measurable.iterate k hA)]
    exact tsum_congr fun n => (measure_firstHit_eq hf hA hAfin n).symm

/-- **Kac's formula, for any measure.** For a measure-preserving map, the integral of the return
time over `A` is the measure of the points that ever meet `A`. No finiteness, conservativity or
ergodicity is assumed. -/
theorem lintegral_returnTime (hf : MeasurePreserving f μ μ) (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  rw [lintegral_returnTime_eq_tsum hf.measurable hA, tsum_measure_lt_returnTime hf hA]

/-! ### Kac's formula for a finite measure, by the telescope -/

section Finite

variable [IsFiniteMeasure μ]

/-- Kac's formula as a series for a finite measure, proved by telescoping from the whole space. -/
theorem tsum_measure_lt_returnTime_of_isFiniteMeasure (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    ∑' n : ℕ, μ (A ∩ {x | (n : ℕ∞) < returnTime f A x}) = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  simp only [inter_lt_returnTime]
  have hmeas := measurableSet_notYet hf.measurable hA
  have htail : Tendsto (fun N => μ (notYet f A N)) atTop (𝓝 (μ (⋂ n, notYet f A n))) :=
    tendsto_measure_iInter_atTop (fun n => (hmeas n).nullMeasurableSet) antitone_notYet
      ⟨0, measure_ne_top μ _⟩
  have hsum := (ENNReal.tendsto_nat_tsum fun n => μ (A ∩ f ⁻¹' notYet f A n)).add htail
  have heq : (fun N => ∑ n ∈ Finset.range N, μ (A ∩ f ⁻¹' notYet f A n) + μ (notYet f A N))
      = fun _ : ℕ => μ univ :=
    funext (sum_measure_inter_notYet hf hA)
  rw [heq] at hsum
  have h1 := tendsto_nhds_unique hsum tendsto_const_nhds
  have hU := measurableSet_iUnion_preimage_iterate hf.measurable hA
  rw [iInter_notYet, ← measure_add_measure_compl hU] at h1
  exact (add_left_inj_of_ne_top (measure_ne_top μ _)).mp h1

/-- **Kac's formula for a finite measure**, by the telescope: the integral of the return time over
`A` is the measure of the points that ever meet `A`. -/
theorem lintegral_returnTime_of_isFiniteMeasure (hf : MeasurePreserving f μ μ)
    (hA : MeasurableSet A) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = μ (⋃ k : ℕ, f^[k] ⁻¹' A) := by
  rw [lintegral_returnTime_eq_tsum hf.measurable hA,
    tsum_measure_lt_returnTime_of_isFiniteMeasure hf hA]

/-! ### Ergodicity: almost every point meets `A` -/

/-- For an ergodic map of a finite measure space and `μ A ≠ 0`, almost every point meets `A`.
Finiteness is used only through `MeasurePreserving.conservative` (Poincaré recurrence). -/
lemma measure_iInter_notYet_eq_zero (hf : Ergodic f μ) (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    μ (⋂ n, notYet f A n) = 0 := by
  have hfm := hf.toMeasurePreserving.measurable
  -- the points meeting `A` infinitely often form a strictly invariant set
  set V : Set α := ⋂ m : ℕ, ⋃ n ∈ {n : ℕ | m ≤ n}, f^[n] ⁻¹' A with hV
  have hVmeas : MeasurableSet V :=
    MeasurableSet.iInter fun m => MeasurableSet.biUnion (to_countable _)
      fun n _ => (hfm.iterate n) hA
  have hVmem : ∀ x, x ∈ V ↔ ∃ᶠ n in atTop, f^[n] x ∈ A := by
    intro x
    simp only [hV, mem_iInter, mem_iUnion, mem_ofPred_eq, mem_preimage, frequently_atTop,
      exists_prop]
  have hVinv : f ⁻¹' V = V := by
    ext x
    simp only [mem_preimage, hVmem, frequently_atTop]
    constructor
    · intro h m
      obtain ⟨n, hn, hmem⟩ := h m
      exact ⟨n + 1, by omega, by rwa [Function.iterate_succ_apply]⟩
    · intro h m
      obtain ⟨n, hn, hmem⟩ := h (m + 1)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      exact ⟨n', by omega, by rwa [Function.iterate_succ_apply] at hmem⟩
  -- Poincaré recurrence puts almost all of `A` inside `V`, so `V` is not null
  have hAV : A ≤ᵐ[μ] V := by
    filter_upwards [hf.toMeasurePreserving.conservative.ae_mem_imp_frequently_image_mem
      hA.nullMeasurableSet] with x hx hxA
    exact (hVmem x).mpr (hx hxA)
  have hVne : μ V ≠ 0 := fun hzero => hA0 (measure_mono_null_ae hAV hzero)
  -- ergodicity then makes it conull
  have hVc : μ Vᶜ = 0 :=
    (hf.toPreErgodic.measure_self_or_compl_eq_zero hVmeas.nullMeasurableSet
      (by rw [hVinv])).resolve_left hVne
  refine measure_mono_null (fun x hx => ?_) hVc
  simp only [mem_iInter] at hx
  simp only [mem_compl_iff, hVmem, frequently_atTop, not_forall, not_exists, not_and]
  exact ⟨0, fun n _ hmem => (mem_notYet_iff (n + 1) x).mp (hx (n + 1)) n (by omega) hmem⟩

end Finite

/-! ### Kac's formula for ergodic maps -/

section Probability

variable [IsProbabilityMeasure μ]

/-- **Kac's formula.** For an ergodic map of a probability space and `μ A ≠ 0`, the integral of the
return time over `A` is `1`. -/
theorem lintegral_returnTime_eq_one (hf : Ergodic f μ) (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    ∫⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = 1 := by
  rw [lintegral_returnTime hf.toMeasurePreserving hA]
  have hU := measurableSet_iUnion_preimage_iterate hf.toMeasurePreserving.measurable hA
  have h0 : μ (⋃ k : ℕ, f^[k] ⁻¹' A)ᶜ = 0 := by
    rw [← iInter_notYet]
    exact measure_iInter_notYet_eq_zero hf hA hA0
  rw [prob_compl_eq_one_sub hU, tsub_eq_zero_iff_le] at h0
  exact le_antisymm prob_le_one h0

/-- **The mean return time to `A` is `1 / μ A`.** For an ergodic map of a probability space and
`μ A ≠ 0`, the average of the return time over `A` is `(μ A)⁻¹`. -/
theorem setLAverage_returnTime (hf : Ergodic f μ) (hA : MeasurableSet A) (hA0 : μ A ≠ 0) :
    ⨍⁻ x in A, (returnTime f A x : ℝ≥0∞) ∂μ = (μ A)⁻¹ := by
  rw [setLAverage_eq, lintegral_returnTime_eq_one hf hA hA0, one_div]

end Probability

end Kac
