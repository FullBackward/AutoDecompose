# 05. The abstraction

| | |
|---|---|
| Status | Draft 0.3, 19 December 2026. The record level and its two laws are new, and the owner has not reviewed them. Ours; survey N found no abstraction of a decomposition across proof assistants |
| Part of the thesis | Part 2, the abstraction. It is what "for all formal languages" needs |
| Needs | [02](02-graph.md), [04](04-linkage.md) |

## Definitions

**Abstraction.** An abstraction is a rule that maps each statement to an *abstract statement*
and each decomposition graph to an *abstract graph*, such that each link of the graph goes to a
link of the abstract graph with the same relations of file 04.

**What an abstraction forgets and what it keeps.** This is the choice that defines one
abstraction. A first proposal:

| Forgets | Keeps |
|---|---|
| The names of bound variables | The logical form: "for all", "exists", "and", "or", "if", "not", equality, order |
| The names of the constants of a library | Which places hold the same constant |
| The order of the assumptions | The relations of file 04: between child and parent, and between children |
| The text and the notation of the language | Which parts of a child come from the parent, and which are new |

**Same kind.** Two decompositions are of the same kind, for an abstraction, when their abstract
graphs are equal after a renaming of the vertices.

**Schema.** A schema is an abstract decomposition: a parent pattern, child patterns, and the
relations between them, with variables in the places that the abstraction forgot.

**Fits.** A schema fits a statement when values for the variables of the parent pattern make the
pattern equal to the statement.

**Instance.** An instance of a schema is a decomposition of the same kind as the schema.

**The requirement across languages.** For each formal language there is its own rule into the
same abstract graphs. When one theorem with one decomposition is written in two languages, the
two rules give the same abstract graph.

**Level.** An abstraction has a level, which is what it keeps. A finer level keeps more. The
table above is one level. It is coarse, and it serves to say that two decompositions are of the
same kind.

**The record level.** The record level is the level that carries a statement from one proof
assistant to another. A record is a statement of a simply typed logic over named concepts
(decision of 13 December 2026). At this level the abstraction keeps the concept of each
constant. It forgets only the name that one library gives to the concept.

**Up and down.** For a proof assistant X, the rule *up* maps a statement of X to its record.
The rule *down* maps a record to a statement of X.

**The return law.** For each statement s of X, the statement that *down* for X makes from the
record of s is equivalent to s, and X proves the equivalence. The two texts need not be
identical (the owner, 19 December 2026). So a record can have one normal form for all proof
assistants.

**The transfer law.** For each statement s of X and each other proof assistant Y, the statement
that *down* for Y makes from the record of s is equivalent to s, or the rule reports what Y
lacks.

**Loses nothing.** The record level loses nothing for a statement when the two laws hold for
that statement. This is the owner's requirement of 19 December 2026: the transformation "is
not losing details", it is "not producing two different statements", and "they should be
equivalent", also "when going from the abstraction back down to the original proof assistant".

## Why it is defined this way

- Without an abstraction, a decomposition in Lean and the same decomposition in Isabelle are two
  unrelated graphs. The abstraction is the object that makes the theory hold across languages.
- "Same kind" replaces the move labels of the library. A label is a judgement; "same kind" is a
  relation that a program can decide when the abstraction is fixed.
- A schema is what a library of decompositions should hold. Our library holds instances only.
- **The abstraction does not carry the whole difference between two languages.** Two languages
  differ in the logic, in the library and in the prover (file 12, "Between two languages"). The
  abstraction removes the difference of notation and of names. The difference of the library is
  context to build (file 01). The difference of the prover is the reach (file 07).
- **Two levels, for two uses.** A statement cannot go down again from a level that forgets
  which concept a constant is. So the harness needs the record level, which loses nothing. The
  theory of decomposition needs a coarser level, at which two decompositions with different
  constants can be of the same kind.
- **The two laws are not checked in the same way.** In the return law, both statements belong
  to one proof assistant, so that proof assistant can prove the equivalence. In the transfer
  law, no proof assistant holds both statements. The owner's direction of 19 December 2026 is
  that this law rests on a symbolic method, by concepts first (survey W).

## Where it comes from

| Element | Source | Tag |
|---|---|---|
| The form: two formal systems and an effective mapping between their languages, classified by which theorems the mapping keeps | Giunchiglia and Walsh, 1992 | reported by a reader |
| A graph of one term that is the same when names change | Blaauwbroek, 2024 (Coq): "Two terms are equal if and only if their graph encodings are equal" | reported by a reader |
| A part of a graph collapsed to one vertex. Barkeshli and others name this step "abstraction". It is not the abstraction of this file: it is our "lemma" and our "context to build" | Barkeshli, Douglas, Freedman, 2026, Section 2.3; TacMiner, 2025 | the first checked by the writer; the second reported by a reader |
| A stored schema that applies "when a typed substitution makes its conclusion definitionally equal to the goal" | ProofEvolve, 2026 (Lean) | checked by the writer |
| "A future project might be to extract some 'foundation-independent' picture of mathematics" | Barkeshli, Douglas, Freedman, 2026 | checked by the writer |

## Example

Not yet. An example needs one decomposition in two proof assistants. A source exists: the
benchmark ITPEval has 58 real theorems with their helper lemmas in four assistants
(`docs/research/survey-L-cross-prover-decomposition-2026-11-16.md`). It does not record which
lemma serves which theorem.

## Limits

- **An abstraction can be too coarse or too fine.** If it forgets too much, all decompositions
  are of the same kind. If it forgets too little, no two are.
- **Libraries differ.** A constant of Mathlib and the matching constant of Isabelle's library can
  have different definitions. "Which places hold the same constant" is exact inside one
  statement; across libraries it needs an alignment of constants, which is a separate problem.
- **A schema that brings in a new statement has a parent pattern that is one variable.** It fits
  every statement. So "fits" cannot rank schemas (file 07).

## Open questions

1. What the abstraction keeps. This is the main design decision of the thesis. A test of a
   choice: do persons agree with it on which decompositions are "the same idea"?
2. One abstraction, or a family from fine to coarse?
3. How to build a schema from two or more instances. The operation is anti-unification
   (`local/to-read.md`, section 4). Nobody has done it for the library.
4. Can the requirement across languages be a theorem for a part of logic, or is it only a test
   on examples? The owner's direction, 26 November 2026: research it through the definition of
   each language and the range of its context. A first step: find the part of the logic that
   Lean, Isabelle and Rocq share, and state the requirement for that part.

## History

- 24 November 2026. "Schema level" and "example level" in the answer on the mapping idea.
- 25 November 2026. A file on schemas and matches, written beside the demo. Withdrawn.
- 25 November 2026. This version: the abstraction first, the schema as an abstract decomposition.
- 26 November 2026. Added: what the abstraction does not carry between two languages, after the
  owner's direction on the definition of a language and the range of its context. The word
  "abstraction" of Barkeshli and others is marked as a different sense.
- 19 December 2026. Added, as a draft of the assistant: the level of an abstraction, the record
  level, the rules up and down, the return law, the transfer law and "loses nothing". The
  reason is the owner's requirement of the same day that the abstraction keeps enough detail
  for the way down, into each other proof assistant and back into the first. The table of what
  the abstraction forgets is now one coarse level, and open question 2 has a first answer: at
  least two levels. The owner has not reviewed this wording.
- 19 December 2026. The owner chose the form of the return law: the statement that comes back
  must be equivalent, with a proof by the proof assistant, and it need not be the identical
  text.
