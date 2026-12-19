# AutoDecompose

Rule-based decomposition of hard theorem-proving problems into Putnam-level
lemmas, each handed to a bounded "student" agent that closes its leaves with
sledgehammer and the Isabelle Pool Server's `fill_sorries`. The aim is a
small-scale, controlled scaling study: the model is held fixed and only the
harness varies, which is the experiment Prove2Me (arXiv 2608.28433) leaves open.

This repository is at the design stage. It holds the research note that
motivates the work, the six literature surveys behind it, a plan for a library
of harvested decompositions with the three surveys behind that; the code
layout is not decided yet.

## The question

Does automation at the proof-closing step (the human habit of writing the
argument and calling sledgehammer at the end) save a model reasoning, and does
that saving survive when a problem is split into pieces and the pieces into
subagents? Two quantities are measured, not the solve count alone:

- **tokens per closed leaf**, model fixed, harness varied;
- **decomposition correctness**: whether the lemma statements a rule produces
  are true, well-typed in context and sufficient for the parent.

Putnam-level problems are the *unit* of a student task here, not a benchmark
to beat. The decomposition is to be driven by rules drawn from verification
practice, mathematics and skill files rather than by free generation, so that
it is less random and checkable before any proof effort is spent.

## Where this sits

Three repositories, each with one role:

| Repository | Role |
|---|---|
| `Isabelle-Pool-Server` (IPS) | The prover oracle: warm sessions, the staged `fill_sorries`, sledgehammer, nitpick, the Isabelle symbol table. Makes no model calls. |
| `nearAI_Isabelle` | The student: a minimal upstream-derived agent harness (arms `plain` and `skeleton_forced`), its verifier and run queue. The controlled comparison of per-goal sledgehammer against skeleton-plus-filler runs there. |
| `AutoDecompose` (this repo) | The orchestration above both: statement objects, decomposition rules, sketches that import open children, scheduling of students, the cost model. |

The rule for what goes where: anything that needs Isabelle becomes an IPS
endpoint; anything that needs a model lives here; the student stays the
nearAI_Isabelle harness, imported rather than copied.

## Documents

- `docs/research-pipeline-2026-11-10.md`: the research note. Sections 1-3
  distil what the literature has evidence for (twelve design rules);
  Section 4 proposes a pipeline (plan, blueprint, fill, leaf prover, revise,
  verify) and its cost model; Section 5 lists what would settle the open
  points; Section 6 records the owner's framing and reads Prove2Me's
  statement-object model against it; Section 7 reads large proving projects
  and other harnesses' decomposition procedures (surveys D-F) against the
  pipeline and proposes the changes they imply.
- `docs/research/survey-A-systems-2026-11-10.md`: about 45 LLM theorem-proving
  systems, 2022-2026, with budgets and source URLs.
- `docs/research/survey-B-practice-2026-11-10.md`: Isabelle and Lean automation
  practice, agent-loop lessons, prompting evidence, 19 design rules with sources.
- `docs/research/survey-C-frontier-2026-11-10.md`: IMO 2025-26 results,
  PutnamBench state, authors' accounts of what solved the hardest problems,
  costs, Isabelle-specific work.
- `docs/research/survey-D-verification-projects-2026-11-11.md`: large
  verification projects (seL4 and its proof-engineering studies, AutoCorrode,
  LLM work on verification codebases, CompCert and others) and what they say
  about decomposition, interfaces, cost and scale.
- `docs/research/survey-E-mathematics-projects-2026-11-11.md`: large
  mathematics formalisations, AI-run (Prove2Me, the FLT run, the agent swarm,
  AutoformBot, Munkres in Isabelle) and human-run (LTE, PFR, the Equational
  Theories Project, Flyspeck, the AFP).
- `docs/research/survey-F-decomposition-procedures-2026-11-11.md`: how 33
  published and six local harnesses decompose, step by step, compared on
  eleven fields, with 18 candidate rules in their Isabelle form.
- `docs/library-plan-2026-11-12.md`: the plan for a library of decompositions
  and formalisation skills harvested from large projects by a swarm of agents:
  entry kinds, skills to reuse, retrieval, the harvest protocol, the entry
  template, the start set, build order, and the owner's open decisions.
- `docs/research/survey-G-claude-research-skills-2026-11-12.md`: 55 Claude
  skills, plugins and subagent definitions for broad research, with the design
  patterns that make the good ones work.
- `docs/research/survey-H-code-and-formal-search-2026-11-12.md`: code search
  (GitHub, grep.app, Sourcegraph, searchcode), formal-library search (AFP,
  FindFacts, Loogle, blueprint graphs), existing formalisation skill files,
  bulk-access recipes and licences.
- `docs/research/survey-I-search-orchestration-2026-11-12.md`: multi-agent
  research architectures, systematic-review and repository-mining methodology,
  curated catalogues, and a harvest protocol with an entry template.
- `docs/research/survey-J-decomposition-automation-2026-11-15.md`: how the
  splitting of a goal has been automated outside the LLM harnesses of survey F
  (proof planning, lemma discovery, cut introduction, learned subgoals,
  verification-condition splitting, rule catalogues), with the goal features
  each mechanism keys on.
- `docs/research/survey-K-decomposition-experiments-2026-11-15.md`: what has
  been measured about decomposition (oracle experiments, ablations, error
  rates), about proof structure in human corpora, and about feature and graph
  representations of goals and proofs; what has not been measured.
- `docs/features-and-literature-review-2026-11-15.md`: the review of surveys J
  and K and of the feature extractors in `library/features/`.
- `docs/research/survey-L-cross-prover-decomposition-2026-11-16.md`: whether
  decomposition across proof assistants has been done before (methods above the
  prover, corpora aligned across assistants, transfer of a lemma skeleton).
- `papers/`: survey M, anchored on two papers of November 2026 (Turing Agent
  and MathEye). One folder for each of 28 works, with the source and an
  analysis note; `papers/survey-M-results-2026-11-21.md` gives the results
  (the split check and its gaps, the scaling problem of Prove2Me, what
  companies add, public data on machine-made splits). The PDFs stay on disk
  and are not committed.
- `papers/survey-N-results-2026-11-25.md`, `papers/survey-O-results-2026-11-26.md`
  and `papers/survey-P-results-2026-11-26.md`: earlier formalisations of a
  decomposition as a graph, how other works measure a prover, and HOL Light as
  a language for the thesis.
- `papers/survey-Q-results-2026-12-12.md` to `papers/survey-W-results-2026-12-19.md`:
  the surveys for the universal harness. Q: one representation for formal
  problems, and the choice of a proof assistant. R: programs written as
  functions of the logic, with six examples in Lean, Isabelle and Rocq. S:
  PutnamBench and NTP4VC in the three proof assistants. T: how programs are
  verified today. U: a tool for one problem, with a person who reviews the
  decomposition. V: one result from parts that different proof assistants
  proved. W: a guarantee for the conversion from a specification to a statement
  of a proof assistant, with a Rocq file that shows what a realization check
  guarantees.
- `papers/sources-index.md`: each source that was checked for the universal
  harness, by subject, with how far it was read and where it is used; and a
  list of every survey of the repository.
- `definitions/`: the definitions of the thesis on decomposition. Start at
  `definitions/README.md`.

## The decomposition library

`library/` holds harvested decompositions and formalisation skills, each with
its code copied whole from a pinned commit and a checked specification of why
it is good; start at `library/README.md`. The harvest follows
`library/protocol.md` and is run by the saved workflow
`.claude/workflows/harvest-library.js`, whose roles are defined in
`.claude/agents/` and `.claude/skills/harvest-decompositions/`. Every run spends
tokens and needs the owner's go-ahead.

`library/features/` holds features of every entry, extracted by code alone
(`library/tools/features/feature_graph.py`, `library/tools/features/feature_terms.py`): a graph
of the declarations each entry copies and which mentions which, and the
structure of its statements and proofs. A rerun gives the same bytes; see
`library/features/README.md`.

The experimental evidence the note cites (pass-1 analysis, rep-1 analysis, the
three-run comparison table) stays in `nearAI_Isabelle/docs/`.

## Artifacts

Five pages from the work in this repository are published as Claude artifacts.
Each one is a single web page on claude.ai. An artifact is private to its owner
until the owner shares it, so a link below opens only for a person who has
access.

| Date | Artifact | What it shows | Where its content comes from |
|---|---|---|---|
| 16 November 2026 | [Library Decomposition Graphs](https://claude.ai/artifact/SsvTFMjx9cmNwn6MUQ832Z) | A viewer with two panes. The reader picks an entry of the library. The page draws the graph of its declarations with the parent first, and it gives the reasons why the entry is recorded as a good decomposition. | `library/tools/features/graph_viewer.py`, which writes a page of the same kind to `library/features/graph-viewer.html` |
| 30 November 2026 | [Decomposition Graph Example](https://claude.ai/artifact/666Svjngbr2bm47sinQxW4) | One worked example, "6 divides n³ − n" with two children, as one graph of statements, with the context for Lean and for Isabelle. | A drawing for the discussion of `definitions/05-abstraction.md`. Its facts on the two libraries are not checked. |
| 13 December 2026 | [Route 3 showcase](https://claude.ai/artifact/DKX7txm6g4nLDWnT5yfqSc) | Six small programs written as functions of the logic, in Lean, Isabelle and Rocq, with the record that the three texts share and the gaps that each proof assistant leaves. | `papers/survey-R-results-2026-12-13.md`, whose appendices hold the three source files |
| 13 December 2026 | [Option B showcase](https://claude.ai/artifact/KKD9FKmmddvT9m1CL5UsDS) | Routes 1 and 2 on real items of PutnamBench and NTP4VC, in Lean, Isabelle and Rocq. Five problems in their three statements, one program with its verification condition, and what the division of integers means in each proof assistant. | `papers/survey-S-results-2026-12-13.md`, whose appendices hold the files and the counting script |
| 19 December 2026 | [Universal harness workflow](https://claude.ai/artifact/S3yoY7DifNFWpmU27daEps) | The workflow of the harness in nine steps as one diagram, the three layers, the symbolic checks of equivalence between Lean, Isabelle and Rocq (the return law, the method by concepts, a proof for each pair), and the library check that advises a proof assistant, on one C function as the running example. | `papers/survey-W-results-2026-12-19.md` and `definitions/05-abstraction.md`. The page and its check files are in the untracked folder `local/harness-workflow-page/` |

Two more pages are generated in the repository and are not published. They are
`library/features/atlas.html` and `library/features/graph-viewer.html`, and
`library/features/README.md` gives the commands that write them.

## Conventions

- Anything that spends money (a model call on the owner's key) needs the
  owner's explicit go-ahead for that run.
- Never copy an Isabelle symbol table: Unicode and `\<name>` handling goes
  through the IPS translator and `GET /api/v1/symbols`.
- Commits carry a full message, one logical change each; the owner pushes.
