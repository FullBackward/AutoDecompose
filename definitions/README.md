# Definitions

This folder holds the definitions of the thesis on decomposition. The purpose is to refine them:
to make each definition exact, to find where it fails, and to record each change.

All files are drafts of 25 November 2026. No definition here is agreed or tested yet.

## The order, as the owner set it on 25 November 2026

1. **The decomposition is defined first** (file 01). A statement is represented by children that
   are enough to prove it, with a checked justification. To decompose is a process.
2. **A graph theory is developed from that definition** (files 02 to 05): the graph, its
   properties, its linkage, and an abstraction. The graph is an abstraction of the decomposition
   of a lemma that is to be proved. It is not a record of proof steps, and not a list of which
   name mentions which.
3. **A conversion takes a problem in a formal language into the graph** (file 06).

The theories of cost, of the best size of a lemma, of scaling and of translation come after, and
they use the graph (files 07 to 10).

The definitions rest on the thesis. They do not rest on the demo in `local/demo/`.

## What is adopted and what is ours

Survey N (`papers/survey-N-results-2026-11-25.md`) looked for earlier formalisations.

| File | Adopted from earlier work | Ours |
|---|---|---|
| 01 | That the children must be sufficient, with a check | The process view; the name "proposed decomposition" |
| 02 | The whole base graph, and the refinement of a link | The statement of what the graph is not |
| 03 | Reach, depth, least cost, the cost of a shared child, the necessary statement | Width for proofs; idle child; independent children |
| 04 | "Supplies an object"; "relies on" | The relations from a child to its parent; "cover"; what a child adds |
| 05 | The form of a definition of abstraction; a schema with a match | What the abstraction keeps; "same kind"; the requirement across languages |
| 06 | A statement as a graph, for one assistant | The conversion of a problem; its four requirements |

Files 04, 05 and 06 are where the thesis can add something new.

## How to read a file

| Part | What it holds |
|---|---|
| Definitions | Each term, in plain sentences |
| Why it is defined this way | The reason for each choice |
| Where it comes from | The earlier work, with a tag: checked by the writer, reported by a reader, or from memory |
| Example | A real case, with the entry or the file that it comes from |
| Limits | What the definition does not cover |
| Open questions | What is not decided. These are the points to refine next |
| History | Each change, with its date and its reason |

## Rules for a change

1. Change the text under "Definitions", then add one line under "History" with the date and the
   reason. Do not change a meaning without a line in the history.
2. Use one word for one meaning. Define a new term in one file and add it to the index below.
3. Say what is a definition, what is a fact with a source, and what is a conjecture.
4. Each example must be real.
5. Write the important sentences in simple English: short sentences, active voice, no term
   without its explanation.
6. A definition must not depend on one proof assistant, on one tool, or on a picture.

## Index of terms

| Term | File |
|---|---|
| formal system, checker, environment, statement, certificate, check | [00](00-setting.md) |
| extension of the environment, context of a statement | [00](00-setting.md) |
| decomposition, parent, child, justification, represent, sufficient | [01](01-decomposition.md) |
| to decompose, proposed decomposition, transform, direct proof | [01](01-decomposition.md) |
| decomposition with new context, context to build, interface lemma | [01](01-decomposition.md) |
| decomposition graph, vertex, link, alternatives | [02](02-graph.md) |
| definition vertex, relies-on link, the context in the graph | [02](02-graph.md) |
| derivation, leaves, composition, proof, refinement of a link | [02](02-graph.md) |
| derivable from a set, provable in the graph, necessary statement | [03](03-properties.md) |
| fan-out, depth, width, shared child | [03](03-properties.md) |
| idle child, independent children, false child | [03](03-properties.md) |
| cost of a derivation, least-cost derivation | [03](03-properties.md) |
| part, case, smaller instance, stronger form, supplier, new fact | [04](04-linkage.md) |
| what a child adds | [04](04-linkage.md) |
| supplies an object, assumes, cover, same family, relies on | [04](04-linkage.md) |
| abstraction, abstract statement, abstract graph, same kind | [05](05-abstraction.md) |
| schema, fits, instance | [05](05-abstraction.md) |
| problem, statement graph, conversion | [06](06-conversion.md) |
| rule of decomposition, match, matching problem | [06](06-conversion.md) |
| prover, budget, proved, refuted, open, cost of a statement | [07](07-cost-and-effectiveness.md) |
| effectiveness, effective, best decomposition | [07](07-cost-and-effectiveness.md) |
| reach, feasible decomposition (earlier name: admissible), decomposition number | [07](07-cost-and-effectiveness.md) |
| probability of success, measured probability, stopping rule | [07](07-cost-and-effectiveness.md) |
| estimate of the probability of success, quality of an estimate, calibrated, "Putnam level" | [07](07-cost-and-effectiveness.md) |
| the premise and the core hypothesis | [12](12-core-hypothesis.md) |
| rule of choice, uncertainty of a proposer | [12](12-core-hypothesis.md) |
| size, failure rate, overhead of a lemma, checkpoint law | [08](08-checkpoint-law.md) |
| development, worker, work, longest chain, speed-up, scaling problem | [09](09-development-and-scaling.md) |
| re-verification, interference, drift, stable statement | [09](09-development-and-scaling.md) |
| informal statement, autoformalisation, faithful, audit set, probe, vacuous | [10](10-faithfulness.md) |
| the terms of the library | [11](11-library-terms.md) |

## What is a definition and what is not

- Files 00 to 07, 09 and 10 hold definitions and a few facts with sources.
- File 08 holds a **conjecture**. Nobody has tested it.
- File 12 holds the **core hypothesis** of the thesis. Part 1 is the owner's stopping rule, and
  the owner confirmed part 3. The wording of part 2 is not final.
- The relations of file 04 and the abstraction of file 05 are proposals. They are not exact yet.

## History of the folder

- 25 November 2026. First version, ten files. It started from one tactic step and from the demo.
- 25 November 2026. The owner asked for definitions that rest on the thesis, in the order above,
  and for a survey of earlier formalisations.
- 25 November 2026. After survey N the owner decided that sufficiency is part of the definition.
  The folder was rewritten: twelve files.
- 26 November 2026. The context was brought in (files 00, 01, 02, 04), the reach was added
  (file 07), and the core hypothesis got its own file (12).
- 26 November 2026. The owner stated the purpose of the theory and confirmed part 3 of the
  hypothesis: a rule of choice, and its transfer between languages (file 12). The relation to the
  proof hypergraph of Barkeshli and others was added (files 02 and 05).
- 26 November 2026. The owner removed "A Graph Theory" from the title and added a thing to
  measure: what kind of statement is of Putnam level (file 07, "description of the reach").
- 26 November 2026. The owner replaced the count "far fewer parts" in part 1 of the hypothesis by
  a stopping rule at the reach (files 07 and 12).
- 26 November 2026. The owner prefers probability measurements. Each measure of file 07 is now
  stated with the probability of success, and the size of a statement is not used.
- 26 November 2026. The owner withdrew the product rule, part 2 of the hypothesis (file 12).
  The owner's idea for its place, a scale with the Putnam level as its unit, is under discussion
  in file 12, with a note in file 07.
- 26 November 2026. The owner gave the rule of choice the form of a procedure with new attempts,
  and set the order of the methods for the comparison with Putnam problems: symbolic methods and
  the comparison of facts first, a language model last (file 12, "The procedure of choice").
- 26 November 2026. The owner accepted four additions to the procedure and changed the purpose
  from "eliminate" to "reduce" the uncertainty of the agent (file 12).
- 26 November 2026. The owner chose the languages of the thesis and asked to consider HOL Light
  (file 12, "The languages of the thesis"; survey P in `papers/`).
- 26 November 2026. The owner added HOL Light as a language of the theory and of its examples
  (file 12), and made the study of scaling a conditional objective of the proposal (file 09).
- 26 November 2026. "Admissible decomposition" renamed to "feasible decomposition". The
  decomposition number is not used in the proposal, because it cannot be measured (files 07
  and 12).
