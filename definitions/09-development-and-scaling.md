# 09. The development and the scaling problem

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | The theory of the scaling problem. It uses the graph |
| Needs | [02](02-graph.md), [03](03-properties.md), [07](07-cost-and-effectiveness.md) |
| Origin | The term is from the Prove2Me paper, which does not define it. The definition is from the thesis sketch of 24 November 2026 |

## Definitions

**Development.** A development is a statement together with its decomposition graph, in
progress: some statements are proved, some are open, and decompositions are added over time. A large formalisation
project is a development.

**Worker.** A worker is one prover that works on one statement at a time. It can be a person or an
agent.

**Work.** The work W of a development is the sum of the costs of its statements for one worker
(file 07).

**Longest chain.** The longest chain L is the largest total cost on one path from a leaf to the
root, where each statement on the path must wait for the statement before it.

**Finish time.** T(k) is the time in which k workers prove the root.

**Speed-up.** The speed-up of k workers is T(1) / T(k).

**Scaling problem.** The speed-up of k workers on one development is below k. The scaling
problem is to say how far below, from which causes, and how a decomposition can reduce the loss.

**The four causes of the loss.**

| Cause | Definition |
|---|---|
| Shape | No schedule can finish before the longest chain is done: T(k) is at least the larger of W/k and L |
| Re-verification | A change to one statement makes the checker examine other statements again |
| Interference | Two workers change the same unit of text, and one must wait or repeat |
| Drift | The statement of a child changes after its decomposition was checked, so the justification no longer applies; or a worker proves a statement that is not the child that the decomposition needs |

**Stable statement.** A statement is stable when it does not change after a decomposition that
uses it was checked.

## Facts with sources

- **The shape bound.** T(k) is at least max(W/k, L). A simple schedule, in which no worker is
  idle while a statement is ready, finishes in at most W/k + L. These are classical results on
  scheduling (Graham, 1969; Brent, 1974). They are stated here from memory; the two references
  are checked (`local/to-read.md`).
- **What Prove2Me says.** It gives two reasons why the filling of `sorry` in shared files does
  not scale. Reason (i): "whenever a downstream lemma changes, every upstream file that depends on
  it must be recompiled". Reason (ii): "the work is hard to atomize", and edits to the same file
  "interfere with one another". The paper gives no measurement of either
  (`papers/prove2me-2608.28433/note.md`).
- **The link to decomposition.** The proof of a statement uses the statements of its children, never
  their proofs. So a change inside the proof of a theorem makes no other proof invalid. A change
  of a statement makes each proof above it invalid.

## Why it is defined this way

- The Prove2Me reasons are two of four causes. "Shape" is added because it is a limit that no
  platform can remove. "Drift" is added from survey M.
- The definition uses the speed-up because it is one number that an experiment can measure.
- The last fact above is the reason why the scaling problem belongs to this thesis. The loss
  from re-verification and from drift depends on how often statements change, and that depends on
  the decomposition.

## Its place in the proposal

The owner, 26 November 2026: "I really wnat to include it, because it is a practical contribution
to existing systems. But I cannot guarantee it is within my reach. I would prefer list is as a
item to do when the preconditions of it works well as design."

So the study of scaling is a conditional objective of the proposal. It starts when two things
work as designed (file 12): the comparison of a statement with the Putnam level, and the
procedure of choice. The thesis does not depend on it.

## Example

In the Prove2Me corpus, a change to the statement of one card reaches a median of 7 other cards
and at most 13,115 (our sample; `papers/formalpedia-and-library-splits-2026-11-21.md`). This is a
measure of what one change of a statement can make invalid. No measurement of a speed-up exists
in this repository.

## Limits

- **The link holds for theorems, not for definitions.** A proof can depend on the content of a
  definition. A change inside a definition can make other proofs invalid. For this file, the
  "statement" of a definition is its whole content.
- **A proof assistant can still examine files again after a change of a proof,** even when no
  other proof becomes invalid. This is a cost of the build system. Lean's module system, Rocq's
  `.vos` files and Isabelle's sessions reduce it, and nobody has measured by how much
  (`papers/lean-module-system/note.md`, `papers/proof-change-isolation-rocq-isabelle/note.md`).
- **Work and time need one unit.** The bound mixes them without a problem only when each worker
  has the same speed.

## Open questions

1. How to measure interference and drift in a real project. One source: the history of pull
   requests. LeanMarathon reports 0 conflicts in 135 pull requests with fixed statements and
   separate regions for edits.
2. How does the best size of a leaf (file 08) change when the aim is time with k workers, not
   work?
3. Is "independent children" (file 03) enough for a speed-up near k, or is a stable statement
   necessary also?
4. What is the right measure of progress before the root is proved: statements proved, or cost
   done?

## History

- 24 November 2026. Defined in the thesis sketch: the gap between k workers and k times one
  worker, with four causes.
- 25 November 2026. Terms changed to those of files 01 and 02.
- 25 November 2026. Stated with the speed-up. The upper bound W/k + L added. "Drift" made exact
  with the term "stable statement". The limit for definitions added.
- 26 November 2026. The owner gave the study of scaling its place in the proposal: a conditional
  objective, to do when its preconditions work as designed. "Its place in the proposal" added.
