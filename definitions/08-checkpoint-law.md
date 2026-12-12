# 08. The checkpoint law (a conjecture)

| | |
|---|---|
| Status | Conjecture, draft 0.2, 25 November 2026. Not tested |
| Part of the thesis | The conjecture on whether to decompose, and how finely |
| Needs | [07](07-cost-and-effectiveness.md) |
| Origin | The thesis sketch of 24 November 2026 |

This file holds a model and a prediction, not a definition of the theory. It can be wrong.

## Definitions

**Size of a statement.** The size of a statement is the length of its proof for a given prover,
in a stated unit. The unit is not chosen yet; see open question 1.

**Failure rate.** The failure rate of a prover is the probability that it makes an error that it
cannot repair, for each unit of proof that it writes. We write λ for it.

**Cost for each unit.** What the prover spends to write one unit of proof. We write c.

**Overhead of a lemma.** What it costs to state one more lemma and to check the decomposition
that uses it. We write o.

## The model

Five assumptions:

1. The failure rate is the same at each place in a proof.
2. A failure loses the whole attempt on the statement that the prover works on, and nothing more.
3. The leaves of a decomposition are independent (file 03).
4. The overhead is the same for each lemma and does not depend on its size.
5. A statement of size n can be decomposed into leaves of any equal size s.

## What follows

- One attempt on a leaf of size s succeeds with the probability e^(-λs). The prover needs
  e^(λs) attempts on average. So one leaf costs about c·s·e^(λs).
- A statement of size n with leaves of size s has n/s leaves. Its cost is about
  n·(c·e^(λs) + o/s).
- Without a decomposition, s = n, and the cost grows exponentially with n.
- When λs is small, the cost is about n·(c + c·λ·s + o/s). The size of leaf with the least cost is

  > s* = √( o / (c·λ) )

- A decomposition is effective when the statement is larger than about s*.

**Predictions that a test can refute.**

- A prover that fails half as often has an s* that is 1.41 times larger. So a stronger model
  needs fewer and larger lemmas.
- Better automation on the leaves makes λ or c smaller there, and moves s*.
- A higher cost to state and check a lemma makes s* larger. A translator that often states a
  wrong lemma has this effect, because each wrong lemma is lost work.

## Why it is stated this way

- It gives a mechanism for a claim that is otherwise only an observation: below some size a plain
  agent wins, and above it a decomposition wins.
- It has three numbers that an experiment can estimate from traces: λ, c and o.

## Evidence so far

None for the law. One measurement is against assumption 1. In one run of Turing Agent, 11 of 109
claims have 71 % of the failures (computed by us from the published traces;
`papers/turing-agent-2611.21299/traces/README.md`). In the same data, the length of a statement
and its number of failures have a rank correlation of +0.69 for one problem (27 lemmas) and -0.01
for another (108 lemmas).

## Limits

- The model has no term for a hard core: a part of a problem that stays hard at each size of
  leaf.
- The model treats the decomposition as given. The cost to find a good one is inside o, and for
  an invented statement that cost can be the largest of all.
- The model counts work, not time. With workers in parallel the best size can differ (file 09).

## Prior work to compare with

- **Young, 1974,** gives the same form for the best interval between checkpoints of a long
  computation: the square root of twice the cost of a checkpoint over the failure rate. The
  factor of two comes from his assumption that a failure loses half an interval on average. This
  is from memory; the reference is checked (`local/to-read.md`).
- **Sonoda, Akiyama and Uezato, 2026,** give a different mechanism for the value of lemmas: a
  shared part of a proof is solved one time. Their abstract does not use a failure rate.
- A search for this law applied to proofs is not done.

## Open questions

1. The unit of size: tactic steps, tokens of the proof, lines, or the size of the proof term. The
   best unit is the one for which the failure rate is most constant.
2. Is the failure rate nearer to constant inside one kind of relation of file 04?
3. How to add a hard core: a second kind of leaf with its own failure rate?
4. Does the law survive when a failure is detected early, so that less than a whole attempt is
   lost?

## History

- 24 November 2026. Stated in the thesis sketch with the first-order formula.
- 25 November 2026. Terms changed to those of files 01 and 07.
- 25 November 2026. The five assumptions listed. The exact cost of a leaf, c·s·e^(λs), written
  before the approximation. The comparison with Young added.
