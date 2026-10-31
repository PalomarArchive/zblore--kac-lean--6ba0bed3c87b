/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.ENat.Basic

/-!
# The first return time

The one definition the challenge needs, stated here exactly as in `Challenge.lean`.
-/

@[expose] public section

namespace Kac

open Classical in
/-- The first return time of `x` to `A` under `f`: the least `n ≥ 1` with `f^[n] x ∈ A`, and `⊤`
if there is none (for `x ∉ A`, the first hitting time at a time `n ≥ 1`). It is `ℕ∞`-valued so
that a point that never returns has infinite return time. -/
noncomputable def returnTime {α : Type*} (f : α → α) (A : Set α) (x : α) : ℕ∞ :=
  if h : ∃ n : ℕ, 1 ≤ n ∧ f^[n] x ∈ A then (Nat.find h : ℕ∞) else ⊤

end Kac
