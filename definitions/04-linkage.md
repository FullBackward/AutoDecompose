# 04. The linkage: links with a meaning

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026. This file is ours; survey N found no earlier work for formal proofs |
| Part of the thesis | Part 2, the linkage. This is what makes the graph more than a record |
| Needs | [02](02-graph.md), [03](03-properties.md) |

A link of file 02 says only that the children are sufficient. The linkage says how each child
relates to the parent, how the children relate to each other, and what they rely on. There are
three kinds of relation.

## A. From a child to its parent

Each relation below compares the statement of the child with the statement of the parent. The
list is a first draft. The relations are not exact yet; file 06 gives the tool to make them
exact.

| Relation | The child, compared with the parent | Typical moves of the library |
|---|---|---|
| **part** | Its conclusion is a part of the parent's conclusion: one side of an "and", one direction of an "if and only if", the statement for one element | `iff-split`, `extensionality` |
| **case** | It has the parent's conclusion and one more assumption | `case-split` |
| **smaller instance** | It is the parent's statement for a smaller or earlier value, or the step from one value to the next | `induction` |
| **stronger form** | The parent follows from it when a variable gets a value or an assumption is added | `generalise-then-instantiate`, `suffices-or-strengthen` |
| **supplier** | It states that an object exists, or defines one, and other children speak of that object | `witness` |
| **new fact** | Its conclusion shares no part with the parent's conclusion. The justification uses it as a fact | `key-invariant`, `interface-lemma` |

**What a child adds.** Compare a child with its parent and with the environment. The part of the
child that is in neither is what somebody had to invent. A child of the relations "part" and
"case on a given assumption" adds nothing. A "new fact" is all new.

## B. Between the children of one link

| Relation | Meaning | Source |
|---|---|---|
| **supplies an object** | A later child speaks of an object that an earlier child provides | Adopted: Sterling and Harper, 2017, an ordered list in which each item "induces a variable ... which the rest of the sequence may depend on" (checked by the writer) |
| **assumes** | A later child has an earlier child among its assumptions | Ours |
| **cover** | The extra assumptions of a set of "case" children are together always true | Ours for proofs. The nearest earlier statement is a pattern for software requirements: the cases "must ... cover the entire state space" (Darimont and van Lamsweerde, 1996, through a secondary source) |
| **same family** | The children are one statement for different values, for example one for each part of a structure | Ours |

A cover is part of what the justification must prove. It is the place where a case split can
fail without notice.

## C. From a statement to the library

| Relation | Meaning | Source |
|---|---|---|
| **relies on** | The statement names a definition or a theorem of the environment | Adopted: the dependency graphs of libraries (Alama, Mamane, Urban, 2012; the Mathlib network paper, 2026) |

The definition at the end of a relies-on link can be not built yet (file 02). The link then says
which context a statement needs before somebody can prove it.

This relation exists for every proof assistant. For Lean the compiler gives it exactly; our tool
`library/tools/features/lean_deps.lean` prints the names in a statement separately from the names
in its proof.

## Why it is defined this way

- The relations of kind A compare statements, not proof steps. So the same relation holds in
  each formal language, and for a lemma on paper.
- The relations of kind B are the reason why children are or are not independent (file 03).
- "What a child adds" replaces the two families "analytic" and "cut" of the thesis sketch. It is
  a matter of degree, and a program can compute it when statements are graphs (file 06).

## Example

The Friendship Theorem (file 01), read from the three statements:

- Child 1 has the negation of the parent's conclusion as its assumption, and concludes that a
  degree d exists. It is a **supplier**, in the case in which the parent is false.
- Child 3 has the parent's conclusion under the assumption `d ≤ 2`. It is a **case**.
- Child 2 concludes `False` under the assumption `3 ≤ d`. It closes the other **case** by a
  contradiction.
- Between the children: child 1 **supplies** the object d to children 2 and 3. The assumptions
  `d ≤ 2` and `3 ≤ d` **cover** all natural numbers.
- What the children add: the property "regular of degree d" and the number 3. Neither is in the
  parent.

A dependency graph of the same proof says only that the parent's proof names three lemmas.

## Evidence that the relations of kind A are real

The library's move detectors find a move from the text for 80 of 94 entries when the move is one
of `induction`, `case-split`, `witness`, `iff-split`, `extensionality` and `calc-chain`. They
find it for 15 of 64 entries when the move brings in a new statement
(`library/features/terms.md`, section 10.1). The detectors were tuned on the same entries, so
this is an indication.

## Limits

- **The table of kind A is not a partition.** One child can be a case and a supplier. The
  example shows it.
- **A proof has many links.** The move of a library entry is one label for a whole proof.
- **No second person has applied these relations to the library.** Their agreement is unknown.

## Open questions

1. Make each relation of kind A exact as a relation between two statement graphs (file 06). For
   "part": the child's conclusion is the image of a part of the parent's conclusion.
2. Is the list complete? A test: label the children of a sample of entries, and count those that
   fit no relation.
3. Should "what a child adds" be a number, for example the share of the child's statement that
   is in neither the parent nor the environment?
4. The requirements patterns of 1996 are the model to improve on. Their body was not read; see
   `local/to-read.md`.

## History

- 24 November 2026. Two families in the thesis sketch: analytic and cut.
- 24 November 2026. "What the split invents": nothing, an object, a new statement.
- 25 November 2026. A file on arguments of tactics, written from the demo. Withdrawn.
- 25 November 2026. This version: three kinds of relation between statements, after survey N.
