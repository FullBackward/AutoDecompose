# 01. The decomposition

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | Part 1. Every other file is built on this one |
| Needs | [00](00-setting.md) |

## Definitions

**Decomposition.** Let S be a statement and T an environment. A decomposition of S is a finite
list of statements C1 to Cn, with n at least 1, together with a *justification*: a certificate
that the checker accepts as a proof of S in T when C1 to Cn are assumed.

S is the *parent*. Each Ci is a *child*. We say that the children *represent* S.

In symbols: (S; C1, ..., Cn; g) with check(T; C1, ..., Cn; S; g) = accept.

**Sufficient.** The children are sufficient when they are enough to prove the parent. By the
definition above, the children of a decomposition are always sufficient, and a check has shown
it.

**To decompose.** To decompose S is to find children and a justification. It is a process: the
same step applies again to each child, until each statement that is left has a direct proof.

**Proposed decomposition.** A proposed decomposition of S is a list of statements that somebody
intends as children, with no accepted justification yet. It is a plan. It is not a decomposition.

**Transform.** A transform is a decomposition with one child: the parent follows from one
statement, usually the same content in a different form.

**Direct proof.** A direct proof of S is a certificate that the checker accepts for S in T with
no assumptions. It ends the process for S.

**Decomposition with new context.** A decomposition can need concepts that the environment T
does not have. It then has parts of two kinds:

- *context to build*: a list D of new definitions;
- *statements to prove*: the children C1 to Cn, which can name the definitions of D.

The checker accepts the justification in the extension T + D. The parent S names only what is in
T. A child that states a basic property of a new definition is an *interface lemma* of that
definition.

## Three cases of context

| Case | Example | What the decomposition needs |
|---|---|---|
| The context is in the environment | A competition problem | Statements only |
| The context exists in informal mathematics only | The formalisation of a known paper | The definitions are formalised first, then the statements |
| The context does not exist | An open problem that needs a new concept | Somebody must invent the concepts |

In the third case the theory can record the new concept. It cannot predict it. This is a boundary
of the thesis.

## Why sufficiency is in the definition

The owner's reason, 25 November 2026: "if the children cannot prove the parent we are unable to
access their true effectiveness to decompose."

- Without a justification, what is left to do after the children are proved is not known. It can
  be as hard as S. Then no cost and no effectiveness can be assigned to the list (file 07).
- With a justification, the work that is left is exactly the children.
- Most earlier definitions agree. Lever (2026): "an AND node is a decomposition of a goal into
  subgoals, whose validity an oracle (here the Lean kernel) checks". Kowalski (1972) and
  ProofEvolve (2026) also require it. One paper of 2026 uses a weaker relation, "may call or
  consume" (survey N, `papers/survey-N-results-2026-11-25.md`).

## What the definition does not require

Sufficiency is necessary to measure a decomposition. It is not enough to make one good. Each
point below is a property, and a later file defines it.

| Not required | Why it matters | Where |
|---|---|---|
| That each child is true | A false child can never be proved | [03](03-properties.md) |
| That the justification uses each child | An idle child is work for nothing | [03](03-properties.md) |
| That a child differs from the parent | A child that restates the parent saves nothing | [04](04-linkage.md) |
| That the children are independent | Dependent children cannot be proved at the same time | [03](03-properties.md) |
| That the children are easier than the parent | This is the effectiveness | [07](07-cost-and-effectiveness.md) |

## Example

Entry `lean-case-split-mathlib4-d8adc729`, the Friendship Theorem in Mathlib's Archive.

- Parent: `theorem friendship_theorem [Nonempty V] : ExistsPolitician G`
- Child 1: `isRegularOf_not_existsPolitician (hG' : ¬ExistsPolitician G) : ∃ d : ℕ, G.IsRegularOfDegree d`
- Child 2: `false_of_three_le_degree (hd : G.IsRegularOfDegree d) (h : 3 ≤ d) : False`
- Child 3: `existsPolitician_of_degree_le_two (hd : G.IsRegularOfDegree d) (h : d ≤ 2) : ExistsPolitician G`
- Justification: the six lines of the parent's proof (lines 330 to 335 of the source file).

The build of Mathlib accepts this proof, so the children are sufficient. We did not run the check
ourselves.

**Two decompositions with new context.** Entry `lean-suffices-or-strengthen-mathlib4-b3035491`,
Fermat's Last Theorem for exponent 3: the children speak of a structure `Solution`, which the
authors define in the same file for this proof. Entry `lean-key-invariant-mathlib4-3f171129`, the
Erdős–Szekeres theorem: the children speak of `maxIncSequencesTo` and `paired`, which are also
definitions of that file.

## Limits

- **The list of children is a choice.** A proof that uses ten lemmas can be read as a
  decomposition with ten children, or with two children and eight facts of the environment, if
  those eight are proved before.
- **The definition admits a useless decomposition.** One child that is the parent again, with an
  empty justification, is a transform. Only the effectiveness excludes it.

## Open questions

1. May a later child use an earlier child, or an object that an earlier child supplies? In the
   example, children 2 and 3 speak of the degree d that child 1 supplies. Sterling and Harper
   (2017) give an exact form for this: an ordered list in which each item can depend on the items
   before it. File 04 treats it as a link between children.
2. Does the justification count as work? It can be six lines or several hundred.
3. When a parent has a direct proof and no children, is that a decomposition with n = 0? Today:
   no.

## History

- 24 November 2026. "Split" in the thesis sketch: a finite set of children that entails the
  parent.
- 25 November 2026. "Arrow", written from the demo. Withdrawn: the owner asked for definitions
  based on the thesis.
- 25 November 2026. The owner's wording: "A statement S can be represented by C1 to Cn that
  contribute to proving of S, such representaton is called decomposition", and decomposition as
  a process.
- 25 November 2026. After survey N the owner decided that sufficiency is necessary. This version.
- 26 November 2026. "Decomposition with new context" and the three cases of context added. The
  owner asked: for a new question, "if we have not develop the corresponding context, is it
  possible to decompose?" The owner accepted the answer: yes, with parts of two kinds.
