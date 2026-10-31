# kac-lean

[![CI](https://github.com/zblore/kac-lean/actions/workflows/ci.yml/badge.svg)](https://github.com/zblore/kac-lean/actions/workflows/ci.yml)

Kac's return-time formula, machine-checked in Lean 4. Let f preserve a measure μ and let A be a
measurable set. The first return time n_A(x) is the least n ≥ 1 with fⁿ(x) in A, or ∞ if there is
none. Then

    ∫_A n_A dμ = μ(⋃ₖ f⁻ᵏ A),

the measure of the points whose orbit ever meets A. This holds for every measure, with no
finiteness, conservativity or ergodicity assumption. If μ is a probability measure, f is ergodic and
μ(A) > 0, the integral is 1, so the mean return time to A, starting in A, is 1/μ(A).

`Challenge.lean` states three theorems: `Kac.lintegral_returnTime` (the general formula),
`Kac.lintegral_returnTime_eq_one` (the ergodic case) and `Kac.setLAverage_returnTime` (the mean
return time). It imports only Mathlib and defines the return time inline, as `Kac.returnTime`.

## What it is for

Kac's formula is the exact statement that a system comes back to a region as often as the region's
size says it should. For an ergodic map of a probability space, a cell taking up 1% of the space is
returned to every 100 steps on average. It is the quantitative side of Poincaré recurrence, and it
explains why recurrence goes unnoticed in a gas. In an idealised ergodic model where all N particles
sit in one half of the box with probability about 2⁻ᴺ, the mean return time to that state is about
2ᴺ steps. The formula gives only this mean, not the spread of return times or a physical time scale.

Mathlib has Poincaré recurrence, ergodicity and hitting times for stochastic processes, but no
first-return time for a measure-preserving map and no Kac formula. This repository supplies both,
as a standalone project.

## No recurrence hypothesis

The usual statement assumes the map is conservative, so that almost every point of A comes back.
That is needed when the return time is a natural number, because a point that never returns has to
be given some value, and the formula only holds if those points do not count. Here the return time
is valued in ℕ∞ and a point that never returns has return time ∞. Then the formula holds as it
stands. Báez-Duarte's return time in 1964 could also be infinite, but his theorem assumes an
invertible map of a finite measure space. For the shift x ↦ x + 1 on the integers, with counting
measure and A = {0}, the point 0 never returns, and both sides are ∞.

When μ(A) = ∞ both sides are ∞, so the content is the case μ(A) < ∞.

## The proof

`Kac/Basic.lean`. Call a point a first hit at time n if its orbit misses A at times 0, …, n − 1 and
is in A at time n. The first hits at the different times split the points that ever meet A, so the
right side is the sum of their measures. If μ(A) is finite, the first hits at time n have the same
measure as the points of A that have not returned within n steps. Both start at μ(A), and at each
step both lose the same set, the points of A that return at exactly time n + 1. Measure
preservation is used only on preimages. Summing over n gives the series form of the left side, and
the tail-sum formula k = Σₙ [n < k] on ℕ∞ turns it into the integral.

The ergodic case follows: Poincaré recurrence and ergodicity make almost every point meet A, so the
right side is 1.

The same file has a second proof of the finite-measure case, `lintegral_returnTime_of_isFiniteMeasure`,
by telescoping from the whole space. It is the proof from my
[csd-lean4](https://github.com/zblore/csd-lean4) repository, where Kac's formula was added on
24 August 2026 ([the file](https://github.com/zblore/csd-lean4/blob/5feb6fc8c7f3c0842218f08f0d6b736e1c65ad40/CsdLean4/Mathlib/Dynamics/Kac.lean)),
for the ergodic probability case as a series. The general statement, the integral and average
forms, and the first-hit proof are new here.

## Checks

CI runs `lake comparator` through `scripts/verify-comparator.sh` (copied unchanged from Palomar's
template), which requires Lean's kernel, nanoda and con-ron to accept the proof. Palomar's own
pipeline, `palomar-preflight.yml`, runs con-ron separately and decides acceptance. The proofs use
only `propext`, `Classical.choice` and `Quot.sound`; `audit/Axioms.lean` checks this. Four AI-model
reviews I commissioned, Claude Fable 5.1 and OpenAI Astra on 29 October 2026 and again on
31 October, checked the mathematics, the proofs and the Challenge/Solution match; they are not
published.

## Related work

This is not the first formal proof of Kac's formula.

- Sébastien Gouëzel's [Ergodic Theory](https://www.isa-afp.org/entries/Ergodic_Theory.html) entry
  in Isabelle's Archive of Formal Proofs (2015) proves it for conservative maps, with a
  natural-valued return time, and goes further: it proves the formula for induced functions, which
  is not done here. Its step from one time to the next is the same preimage identity as here. The
  general statement here drops conservativity by letting the return time be ∞.
- Báez-Duarte proved the non-ergodic form for invertible maps of a finite measure space in 1964
  ([English translation](https://arxiv.org/abs/math/0505625)).
- On Prove2Me, `MarkovMixing.kac_lemma` states Kac's lemma for irreducible countable-state Markov
  chains in Lean (August 2026), a different setting. Its public page shows the statement, not the
  proof.

Apart from the work cited above, searches on 31 October 2026 found no other formalisation of Kac's
formula in Mathlib, Lean, Coq/Rocq, HOL4 or HOL Light. Such searches cannot be exhaustive.

The formula is due to Mark Kac, "On the notion of recurrence in discrete stochastic processes",
Bulletin of the American Mathematical Society 53 (1947), 1002–1010.

I drafted the Lean with Claude Code.
