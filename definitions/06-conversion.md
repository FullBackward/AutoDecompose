# 06. The conversion: from a formal problem to the graph

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026. Ours; survey N found no conversion of one problem of a proof assistant into a decomposition graph |
| Part of the thesis | Part 3 |
| Needs | [02](02-graph.md), [04](04-linkage.md), [05](05-abstraction.md) |

## Definitions

**Problem.** A problem is a statement that is to be proved, together with its environment.

**Statement graph.** The statement graph of a statement is a small graph of its inside. Its
vertices are: the conclusion; each assumption; each object that the statement binds; each
logical sign with its parts; and each constant of the environment that the statement names. Its
links are: "is an assumption of", "is a part of", "binds", and "names".

**Conversion.** A conversion for a formal language is a rule that takes a statement of that
language to its statement graph. A conversion takes a problem to a decomposition graph with one
unproved vertex, whose inside is the statement graph, and whose "names" links go to the
environment.

**Four requirements for a conversion.**

1. It is defined for each statement of the language.
2. It does not depend on the names of bound variables or on notation.
3. Two statements that the checker treats as equal have the same graph, as far as that is
   possible.
4. With the abstraction of file 05, the same mathematical statement in two languages gives the
   same abstract graph.

**Rule of decomposition.** A rule of decomposition is a schema of file 05, read as a rule that
rewrites a graph: where its parent pattern is found in a statement graph, it adds the child
vertices and one link.

**Match.** A match of a rule in a problem is a place in the statement graph where the parent
pattern of the rule is found.

**Matching problem.** For a problem: find the rules that have a match, and choose a value for
each part of a child that the match does not fix. The first is a search in a graph. The second is
the choice of what the child adds (file 04).

## Why it is defined this way

- The graph of file 02 has whole statements as vertices. A rule must look inside a statement, so
  the statement needs its own graph.
- With statements as graphs, the relations of file 04 become relations between graphs: "part"
  is "the conclusion of the child is found inside the conclusion of the parent". A program can
  then decide them.
- The conversion is the only part of the theory that depends on one language. Everything after
  it works on graphs.

## Where it comes from

| Element | Source | Tag |
|---|---|---|
| A statement of one assistant as a graph, for Coq and for HOL Light | Blaauwbroek, 2024; Wang and others, 2017; Paliwal and others, 2019 | reported by a reader |
| Clauses of a logic program as rules that rewrite a hypergraph, goals as hypergraphs, a step as an algebraic construction | Corradini, Rossi, Parisi-Presicce, 1991 | reported by a reader |
| The theory of rules that rewrite graphs | Ehrig and others, 2006 | from memory; reference checked |

## What exists in this repository

- **A first conversion from source text, for three languages.** The tool
  `library/tools/features/feature_terms.py` reads a statement of Lean, Rocq or Isabelle into a
  tree of binders, logical signs and relations, with its constants. It reads the parent statement
  of 192 of the 229 entries. It works on text, so it does not meet requirement 3.
- **A route through the compiler, for Lean.** Lean is installed since 21 November 2026. The
  script `library/tools/features/lean_deps.lean` already reads compiled statements. A conversion
  from the compiled term is not written.

## Example

The parent of file 01, `[Nonempty V] : ExistsPolitician G`, has a conclusion that is one constant
applied to the graph G, with the assumption that V is not empty. The "names" link goes to the
definition `ExistsPolitician`, whose content is "there is a vertex v such that each other vertex
w is adjacent to v". The statement graph can hold the definition folded or unfolded; the two
choices give different matches.

## Limits

- **When to unfold a definition is not decided.** It changes which rules match (requirement 3).
- **Requirement 4 is a goal.** It needs the alignment of the constants of two libraries.
- **A match says that a rule applies. It does not say that the rule helps** (file 07).

## Open questions

1. Is a conversion from the compiled term possible for Rocq and Isabelle with the tools that
   exist? For Rocq, survey N names a graph of terms (Blaauwbroek, 2024).
2. Does the conversion commute with decomposition: is the graph of a child the result of the
   rule on the graph of the parent?
3. How large is a statement graph for a real theorem, and is the search for a match fast enough?
4. Test of the text conversion that we have: on the 192 parents, how often does the form alone
   give the recorded move? A first run on 25 November 2026 gave 41 as first guess and 74 in the
   first three guesses.

## History

- 25 November 2026. First version. The owner asked for a conversion that takes a problem in a
  formal language into the graph.
