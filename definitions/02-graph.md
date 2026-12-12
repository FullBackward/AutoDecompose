# 02. The decomposition graph

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026. The base graph is adopted from earlier work |
| Part of the thesis | Part 2, the graph |
| Needs | [01](01-decomposition.md) |

## Definitions

**Decomposition graph.** A decomposition graph is a finite set V of statements in one
environment, together with a finite set D of decompositions whose parents and children are all in
V. Each statement of V is a *vertex*. Each decomposition of D is a *link*: it goes from the set
of its children to its parent.

This is a directed hypergraph: one link joins several vertices to one vertex.

**State of a vertex.** A vertex is *proved directly* when a direct proof of it is known. It is
*unproved* when none is known. A vertex can be a statement that somebody intends to prove.

**Definition vertex.** A definition vertex stands for one definition. It is *built* when the
definition is in the environment. It is *not built* when somebody still has to write it.

**Relies-on link.** A statement has a relies-on link to each definition that it names. File 04
lists it among the links with a meaning.

**The context in the graph.** The environment is not outside the graph. It is the part of the
graph that is built and proved. A decomposition with new context (file 01) adds definition
vertices that are not built yet.

**Alternatives.** Two links are alternatives when they have the same parent. One of them is
enough.

**Derivation.** A derivation of a statement S in a graph is a set of links without a cycle such
that S is the parent of exactly one of them, and each child of a chosen link is the parent of
exactly one chosen link or of none. The vertices with no chosen link are the *leaves* of the
derivation.

**Composition, and the second assumption of the theory.** The checker accepts the justification
that results when the justification of one link is put in the place of an assumed child of
another link. In Lean and Rocq this holds because a justification is a function. In Isabelle it
holds because rules compose.

**Fact.** By composition, a derivation of S with the leaves L1 to Lk is one decomposition of S
with the children L1 to Lk.

**Proof.** A proof of S in the graph is a derivation of S in which each leaf is proved directly.

**Refinement of a link.** A refinement of a link is a derivation with the same parent and the
same leaves as the link. It is the same step at a finer level of detail.

## Why it is defined this way

- The graph follows from the definition of file 01 with no new idea: the process of file 01,
  applied again and again, gives statements and decompositions, and these are the vertices and the
  links.
- A vertex is a whole statement. Every close earlier work makes the same choice. The inside of a
  statement is a second, smaller graph (file 06).
- Unproved vertices are part of the graph, because the purpose is to describe a lemma that is
  still to be proved.
- "Refinement of a link" is adopted from Autexier and others (2006). It lets one graph hold a
  decomposition at the scale of a theorem and the finer steps inside it.

## What the graph is not

- **It is not the dependency graph of a library.** That graph has proved declarations only and
  one relation, "uses". It has no alternatives and no unproved vertex.
- **It is not a record of tactic steps.** A link is a relation between statements. The same link
  can be produced by different tactics, in different assistants, or by a person on paper.

## Other forms of graph, and what each adds

The dependency graph is one of several forms. The table says what each form can express. The
sources are in survey N; most entries are reported by its readers and were not checked again.

| Form of graph | Children needed together | Alternatives | Unproved statements | What it adds | Who uses it |
|---|---|---|---|---|---|
| Dependency graph | no | no | no | The relation "uses" between proved items | Libraries; `coq-dpdgraph`; the Mathlib network paper |
| Dependency graph with kinds of link | no | no | yes, in blueprints | A kind for each link; "uses" of a statement apart from "uses" of its proof | Lean blueprints, LeanArchitect; DAPS, with 15 kinds |
| AND/OR graph, or directed hypergraph | yes | yes | yes | Reach, least cost, the cost of a shared child | Kowalski 1972; Gallo and others 1993; HyperTree Proof Search; ProofEvolve; Lever |
| Graph with levels of detail | yes | yes | yes | A link from a step to the finer steps that refine it | Autexier and others 2006; "hiproofs" |
| Ordered list with dependence | yes | no | yes | A later child can use an object of an earlier child | Sterling and Harper 2017 |
| Network of tasks with constraints | yes | yes | yes | Constraints between the children: order, shared values | Planning: Erol, Hendler, Nau 1994 |
| Graph of the inside of a statement | not applicable | not applicable | not applicable | The form of one statement, without names | Blaauwbroek 2024; Wang and others 2017 |
| Rules that rewrite a graph | yes | yes | yes | The process: a step is a rule, a match is a place in a graph | Corradini and others 1991; Grov, Kissinger, Lin 2013 |
| Proof hypergraph of a whole formal system, with one link for each use of an inference rule | yes | yes | only in its larger form, the structural hypergraph | The complete graph of one formal system. A lemma or a definition is a part of it that is made into one vertex | Barkeshli, Douglas, Freedman 2026 |

**The choice of this folder.** The base is the AND/OR graph in its hypergraph form (this file and
file 03). To it we add the levels of detail (this file), the ordered children and the meaning of
links (file 04), the graph of the inside of a statement and the rules (file 06).

**The relation to the proof hypergraph of Barkeshli and others.** The owner, 26 November 2026:
their construction is "more comprehensive, but too detailed", and we cannot use it directly. Their
graph has one link for each use of an inference rule, and it is defined for one formal system. A
link of this folder is a part of their graph that is made into one vertex, at a level that the
reach of a prover sets (file 07). One figure for the difference of grain, from their Section 4.4,
where they cite another work: the longest proof of Mathlib grows from about 600 lines to about
10^104 when it is written with basic terms only. Checked by the writer in Sections 2.1, 2.3 and
4.4.

**The dependency graph is not lost.** Choose one derivation, and replace each link from a set of
children by one plain arrow from each child. The result is a dependency graph. So a dependency
graph is what is left of a decomposition graph when the alternatives, the grouping of children and
the unproved statements are removed.

## Where it comes from

| Element | Source | Tag |
|---|---|---|
| A link from one goal to a set of subgoals; alternative links; open and closed vertices | Autexier, Benzmüller, Dietrich, Meier, Wirth, 2006 | reported by a reader |
| "And-bundle" of the arcs of one inference step; "derivation" | Kowalski, 1972 | reported by a reader |
| Vertices are problems, links are reduction operators | Levi and Sirovich, 1975 | reported by a reader |
| "An AND node is a decomposition of a goal into subgoals, whose validity an oracle (here the Lean kernel) checks" | Lever, 2026 | checked by the writer |
| A link from a refined step to the steps that refine it | Autexier and others, 2006 | reported by a reader |

All are in survey N, `papers/survey-N-results-2026-11-25.md`.

## Example

The Friendship Theorem of file 01 gives a graph with four vertices and one link. The three
children are proved in the source, each by its own proof, so the parent has a proof in the graph.
The proof of child 2 uses further lemmas of the same file; they are further vertices and links.

## Limits

- **A corpus can hold a cycle.** In the Prove2Me corpus we found 87 groups of statements on
  cycles. A graph can hold a cycle; a derivation cannot.
- **A published graph can show a part of the links.** In a sample of 300 proof files of the same
  corpus, the links between files show about 15 % of the lemmas
  (`papers/formalpedia-and-library-splits-2026-11-21.md`).

## Open questions

1. (Answered on 26 November 2026: yes. See "The context in the graph" above.) A new question
   follows: does a definition vertex need its own states beyond "built" and "not built", for
   example "built, but found to be wrong"? Survey E reports many poor definitions by agents.
2. Two links with the same parent and the same children but different justifications: one link
   or two?
3. Does composition hold in practice in each assistant, with time limits? It is assumed, not
   tested.

## History

- 25 November 2026. "Map", written from the demo. Withdrawn.
- 25 November 2026. This version, built on file 01 and on the base graph of the works of
  survey N.
- 25 November 2026. The section on other forms of graph added, after the owner asked what the
  alternatives to a dependency graph are.
- 26 November 2026. "Definition vertex", "relies-on link" and "the context in the graph" added,
  after the owner's point on context. Open question 1 answered.
- 26 November 2026. The proof hypergraph of Barkeshli and others added to the table, with its
  relation to this folder, after the owner judged it too detailed for direct use.
