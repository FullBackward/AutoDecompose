# 10. Faithfulness: from natural language to a formal statement

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | The boundary of the theory: the step before a formal statement exists |
| Needs | [00](00-setting.md), [01](01-decomposition.md) |
| Origin | The question of 24 November 2026 on translation from natural language |

## Definitions

**Informal statement.** An informal statement is a mathematical sentence in natural language,
with the usual notation.

**Autoformalisation.** Autoformalisation is the translation of an informal statement into a
statement of a formal system (file 00) by a program.

**Faithful.** A formal statement is faithful to an informal statement when the two are true in
the same cases, under the reading that the author of the informal statement intended.

**Audit set.** The audit set of a proof is the set of texts that a person must read to know what
the proof proves: the root statement, and each definition that the root statement names, directly
or through another definition.

**Mechanical probe.** A mechanical probe is a test of one property of a formal statement that a
program runs, with no judgement by a model or a person.

**Vacuous statement.** A statement is vacuous when its assumptions contradict each other. It is
true, and it says nothing.

## Facts with sources

- **No checker decides faithfulness.** One side is not formal. Every automatic measure is scored
  by its agreement with human experts.
- **Accepted by the checker is not faithful.** On 227 university-level statements, one agent
  produced statements that Lean accepts for 87.2 %, and 57.7 % passed the semantic test of the
  authors ("Beyond Compilation", 2026; abstract read; in `local/to-read.md`).

## Where faithfulness meets the decomposition

- **The root must be faithful.** A proof of an unfaithful root proves a different theorem.
- **A child does not need to be faithful to anything.** It needs to be true, and the
  decomposition needs its checked justification. The checker decides the second. This is rule 6 of survey E.
- **So the audit set does not grow with the decomposition.** It depends on the root statement
  and its definitions, not on the lemmas.
- **A child that is translated from an informal lemma can still be wrong.** Then the loss is
  work, not correctness: the child is false or is harder than intended.

## Why it is defined this way

- "Faithful" is defined by truth in the same cases, not by similar text. Two statements with
  very different text can be faithful to the same sentence.
- The audit set is defined from the statement, not from the proof, because the checker covers the
  proof.
- The thesis treats translation as an input with an error rate, not as a part of the theory. The
  setting of file 00 has a check; faithfulness has none.

## Example

A probe that found what no judge found: in "Beyond LLM Judge" (2026, Sections 3 and 6 read), a
formal statement about the zeros of a Fresnel integral ordered them by their real part, and the
source orders them by absolute value. The assumptions then contradicted each other. Every model
judge called the statement faithful. A test that replaces the conclusion by an unknown sentence
showed that the proof did not use the conclusion.

## Limits

- **"The reading that the author intended" is not observable.** In practice, faithful means that
  qualified readers agree. The definition here is the aim; a measurement needs a rule such as
  "most of three readers".
- **A probe can reject a statement and cannot accept one.**
- **The audit set can be large.** A root statement in a new area names many new definitions.
  Survey E reports that 61 of 62 definitions made by agents in one project were poor.

## Open questions

1. Can we compute the audit set for the entries of the library? The script
   `library/tools/features/lean_deps.lean` prints the constants of a statement separately from
   those of its proof, which is the necessary input. Nobody has made the count.
2. Is there a formal part of faithfulness that the theory can hold: for example, "the statement
   gives these known special cases", which is a decomposition in the other direction?
3. How does the error rate of translation enter the cost of file 07? One answer is in file 08: a
   wrong child raises the overhead of a lemma.

## History

- 24 November 2026. The terms explained in two answers, on measurement and on mechanical probes.
- 25 November 2026. Terms changed to those of files 00 and 01.
- 25 November 2026. First version here. "Audit set" defined.
