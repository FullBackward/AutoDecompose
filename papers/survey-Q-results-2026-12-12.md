# Survey Q: one representation for formal problems, and the choice of a proof assistant

12 December 2026. Section 9 is an addendum of 13 December 2026. It corrects statements of
sections 2, 4.3 and 5, and it brings section 7 up to date.

## 1. The question and the method

**The question.** On 12 December 2026 the owner gave the universal harness a new form: "there
will still be a high level representation that can represent any formal problem, then each
problem can be converted into a skeleton or something in a proof assistant, but that conversion
does not guarantee the proof assistant has everything it need to represent or solve the problem.
The idea is, different proof assistant can have different capability in solving different
problem, then through a universal representation, we can check which proof assistant is more
suitable for the problem, here we are talking about any form of problem that might be
encountered in the field of formal methods, so not just maths problems."

The survey asks four things about earlier work.

1. Does a representation exist that holds a formal problem and does not depend on one tool?
2. Do tools exist that convert one problem into several proof assistants? What do they do when a
   proof assistant lacks something?
3. Is there evidence, on the same problems, that proof assistants differ in what they solve?
4. Does any work choose the tool for a problem? How is such a choice measured?

**The method.** This is a small survey. It has three sources.

- Survey L of this repository (16 November 2026), whose writer read the sources. It covers
  earlier work above one proof assistant.
- Fourteen web searches on 12 December 2026, two of them extended. The writer read the summaries
  of the results only.
- Two readers, which are agents that fetch a page and report quotations. They opened five
  papers: NTP4VC, AlgoVeri, PutnamBench, the paper of Viennot, Baudart and Lelarge, and the paper
  of Fang and Xiong. The writer opened no paper.

**Tags.**

- **[P]** a reader opened the source on 12 December 2026 and reported the words or the numbers.
- **[L]** from survey L, which read the source.
- **[C]** from survey C of this repository, from file 07 of the definitions, or from the check
  of the references of the proposal (`local/reference-check.md`).
- **[S]** from the summary of a search result of 12 December 2026. The source was not opened.
- **[M]** from the memory of the writer. Not checked.
- **[O]** the owner's own data, in the repository `nearAI_Isabelle`.

**Limits.** Each [S] and each [M] item needs a read before a document cites it. A search that
finds nothing does not show that nothing exists. The readers saw some appendices as a summary
only; section 8 says which.

## 2. The answer in short

- **Each part of the idea exists in some earlier work. No work that this survey found joins the
  parts, and none chooses the proof assistant for a problem.**
- **The nearest work is NTP4VC (January 2026).** It takes 600 verification conditions and gives
  each one in Isabelle, in Lean and in Rocq. Half of them come from a gallery of verified
  programs, and half from real C code, for example parts of Linux and of Contiki. The conversion
  goes through one common representation, the logic of Why3, and about 800 hand-written rules
  for each language [P]. One of its authors is Wenda Li, whom the writer takes to be the owner's
  supervisor.
- **The same problems give very different rates in different proof assistants, and the order
  changes with the kind of problem** (section 4.3). For verification conditions, Isabelle is far
  ahead. For competition mathematics, Lean is far ahead. For the generation of verified code,
  Dafny is ahead of Lean.
- **Each such rate is the rate of three things together:** the proof assistant, its library, and
  the prover that works in it. No study separates them.
- **The choice of a tool for each problem is an established method for automatic provers.** Its
  name is algorithm selection. It has standard measures, and one known trap (section 4.4).
- **A conversion by hand-written rules is costly. A conversion by a language model alone is not
  reliable.** NTP4VC needed more than 2,400 rules [P]. In ITPEval the best model converts 15.2 %
  of files that depend on a real library [L]. This figure is for one attempt of a model, in
  version 1 of ITPEval. Section 9.1 has the figures of an agent, from version 2.
- **No tool that was read returns, as a result, the list of what the target proof assistant
  lacks.** This list is the centre of the owner's idea.

## 3. The idea in five parts

This section is the writer's reading of the owner's words. The owner has not confirmed it.

| Part | What it is |
|---|---|
| Universal representation | One record of a formal problem that names no proof assistant. It holds the statement, the vocabulary that the statement uses, and the kind of problem. |
| Skeleton | A file in the language of one proof assistant, made from the record. The proof assistant accepts it with gaps: the statement is written, each concept is found in the library or declared as an assumption, and each proof is open. |
| Gap report | The list of what the conversion did not get from the proof assistant: the concepts that the library lacks, the features that the logic cannot state directly, and the open proofs. |
| Capability profile | Measured data on what one proof assistant, with its library and its prover, represents and proves, for each kind of problem. |
| Choice | A rule that takes the gap reports and the profiles, and names the proof assistant in which the prover will most probably solve the problem at the lowest cost. |

Two terms help to read the earlier work.

- A problem is **closed** when it carries each definition and each fact that its proof can use.
  A verification condition from Why3 is closed, and so is a problem in the TPTP library.
- A problem is **open** when it names concepts and relies on a library for the facts about them.
  A problem of mathematics in a proof assistant is open.

The representations of section 4.1 are for closed problems. The capability of a proof assistant
shows most on open problems, because there the library does the work.

## 4. Earlier work, part by part

### 4.1 Representations that do not depend on one tool

| Work | What it represents | For which tools | Tag |
|---|---|---|---|
| TPTP | A problem as axioms and a conjecture, in first-order or higher-order logic. Closed | Automatic theorem provers | [S] [M] |
| SMT-LIB | A problem as formulas over fixed theories, for example integers and bit-vectors. Closed | SMT solvers | [M] |
| The logic of Why3 | A proof obligation of a program, over theories. NTP4VC chose it because "its logic system is Simple Typed Theory", which is "close to and entailed by the logic of mainstream ITPs" | Automatic provers, and Coq, Isabelle/HOL and PVS | [L] [P] |
| The formats of the competitions | Each competition in formal methods has its own format for its own kind of problem. TOOLympics 2019 describes 16 competitions | The tools of each competition | [S] |
| OMDoc/MMT (OAF) | The libraries of Coq, HOL Light, IMPS, Isabelle, Mizar and PVS in one format. It holds declarations, not problems to solve | None; it is an export | [L] |
| Logical frameworks (Dedukti, OpenTheory) | Whole proofs in one format, translated to other systems | Proof checkers | [L] |
| Hets, with the language DOL | Specifications in many logics. Hets works on a graph of logics and of translations between them, and each logic has its provers | SPASS, Vampire, Isabelle and others | [S] |
| Math-in-the-Middle | A central ontology of mathematics, with a specification of what each system can do | Computer algebra systems (GAP, SageMath, Singular) | [S] |
| KELPS | "Knowledge Equations", an intermediate form for statements of mathematics, with an ontology of 40 concepts and 180 operators. Rules take it into Lean, Coq and Isabelle | Three proof assistants; statements only | [L] [S] |

**Reading.** A representation for all formal problems does not exist. What exists is one format
for each kind of problem, and three designs that are near the owner's idea.

- Why3 and NTP4VC give the level: a statement in simple type theory over a vocabulary.
- Math-in-the-Middle gives the form of the vocabulary: a central list of concepts, and for each
  system a statement of which concepts it has.
- Hets gives the form of the whole: a graph of translations, with provers at the ends.

### 4.2 One source, several proof assistants

| Work | Source | Targets | How it converts | What it does when the target lacks something | Tag |
|---|---|---|---|---|---|
| Why3 | The logic of Why3 | Coq, Isabelle/HOL, PVS | Drivers; a tool, `realize`, writes a proof skeleton that a person completes | Not read today | [L] [S] |
| NTP4VC | Verification conditions from Why3 and Frama-C | Isabelle, Lean, Rocq | "more than 2400 mapping & rewriting rules written by human experts in ITP, in total" | It leaves out the conditions with one kind of datatype. It adds an axiom when the termination checker of the proof assistant fails | [P] |
| Aeneas | Rust, a safe subset | F*, Coq, HOL4, Lean | A translation to pure functions | The subset is the limit | [S] |
| miniF2F in Rocq | miniF2F in Lean and Isabelle, and the informal text | Rocq | A language model, in stages | 478 of 488 statements were translated | [L] |
| ITPEval | Files in one of four proof assistants | The other three | A language model, one attempt | Best model: 47.4 % of files with their own definitions, 15.2 % of files that depend on a real library | [L] |
| KELPS | Knowledge Equations | Lean, Coq, Isabelle | Rules written by experts | Not read | [S] |
| PutnamBench | Putnam problems, by hand | Lean 4, Isabelle, Coq | Persons | 412 of 640 problems have a Coq version. The authors: "we found that formalizations in one language sometimes do not directly transfer to another" | [P] |

**Reading.**

- A conversion by rules is exact and costly. NTP4VC wrote "~800 expert-written translation rules
  for each of the three target languages" [P]. This agrees with the owner's judgement that a
  full conversion into each proof assistant is too much work.
- A conversion by a language model is cheap. It fails most where the file depends on a library
  [L]. A file that carries its own definitions converts three times as often.
- Each tool either converts a problem or leaves it out. None reports what was missing as data
  that a later step uses.

### 4.3 The same problems in several languages

**Verification conditions (NTP4VC, 600 problems, each in three proof assistants) [P].**

| Prover | Isabelle | Rocq | Lean |
|---|---|---|---|
| Hammer of the proof assistant | Sledgehammer 18.00 % | CoqHammer 5.67 % | none was run |
| Best prover with a language model, 8 attempts | Minilang 11.46 % | Qwen3-235B 3.33 % | DeepSeek-Prover-V2-671B 3.00 % |
| DeepSeek-V3.1, 8 attempts | 6.25 % | 3.17 % | 1.67 % |

A hammer is a tool of a proof assistant that sends a goal to automatic provers. All provers with
a language model together solve 34 of the 600 problems, and the hammers solve 114. The two sets
overlap in 27 problems (this last figure was read as a summary). Section 9.2 shows that these
totals, and the Isabelle rates of the models, need a check before a document cites them.

**Competition mathematics (PutnamBench).**

- Lean: an agent proved all 672 problems [C].
- Rocq: the best published result is 8 of 412 [C].
- Isabelle: in the owner's pilot, a minimal agent solved at least 23 of 36 problems [O].
- The authors on the libraries [P]: "Lean 4 does not yet have a sufficiently extensive library to
  make most geometry problems formalizable." "Coq has an extensive geometry repository called
  GeoCoq, which we utilize for our Coq formalizations." "Isabelle does not have a subtyping
  mechanism, which we made extensive use of in Lean 4."

**Generation of verified code (AlgoVeri, 77 tasks, each in Dafny, Verus and Lean) [P].** The
rates below count a program that passes the verifier and the semantic filter of the authors.

| Model | Dafny | Verus | Lean |
|---|---|---|---|
| Gemini-3 Flash | 40.26 % | 24.68 % | 7.79 % |
| GPT-5.3 Codex | 42.86 % | 11.69 % | 11.69 % |
| GPT-OSS-120B | 28.57 % | 10.39 % | 14.29 % |

A larger benchmark, with different tasks in each language, reports 82 % for Dafny, 44 % for Verus
and 27 % for Lean [S].

**One project (Fang and Xiong, May 2026) [P].** An agent built a verified interpreter for 47
RISC-V instructions. With Rocq "the agent completes the project within 30 minutes", and "a
Dafny-based backend fails to complete verification". The authors' reason: "Rocq exposes a
concrete proof state when a proof attempt fails", which gives the agent "actionable feedback for
repair".

**Reading.**

- The order of the languages changes with the kind of problem. No language is the best for each
  kind.
- The order also changes with the model. In AlgoVeri, Verus is above Lean for one model and
  below it for another.
- So a rate belongs to the proof assistant, its library and the prover together. The thesis
  already says this of difficulty: it is always for a prover.
- The results give four reasons for a difference, and the first three are properties of the
  proof assistant: its automation (the hammers), its library (geometry), its logic (subtyping),
  and the amount of text in that language that a model has seen.

### 4.4 The choice of a tool for a problem

| Work | What is chosen | From what | Result | Tag |
|---|---|---|---|---|
| SATzilla | A SAT solver for each instance | Features of the instance, and a model of the runtime of each solver | It closed 27.7 % to 90.1 % of the gap between the best single solver and the oracle | [S] |
| MachSMT | An SMT solver for each instance | Learned features | 898 more benchmarks solved, in one setting | [S] |
| Where4 | An SMT solver for each goal of Why3 | Measures of the goal; 1,048 goals from 128 programs | It proves more goals than each single solver, in a shorter mean time | [S] |
| TPTP | An automatic prover for a problem | Classes of problems that behave alike across provers, and the results of each prover on the library | A recommendation, with the warning that it may not be right | [S] |
| Sledgehammer | Nothing; it runs several automatic provers on one goal | | | [M] |
| CoCo-Prover (2026) | A route inside Lean | | Lean only | [S] |

**The measures.** The *single best solver* is the tool that solves the most problems alone. The
*virtual best solver* is an oracle that takes, for each problem, the tool that does best on it.
The gap between the two shows how much a choice can gain. A rule of choice is judged by the
share of this gap that it closes [S].

**The trap.** When a tool has randomness, the oracle looks better than it is, because it takes
the best of several noisy runs. One study recommends to estimate the oracle from the expected
result of each tool, not from one run [S]. An agent with a language model has such randomness:
in the NEAR AI run, 33 problems failed in the first pass and the same run again solved 22 of
them [C].

**What was not found.** One extended search found no work in which the choice is among proof
assistants. Survey L made three searches for a harness whose decomposition step is common to two
proof assistants, and found none [L].

### 4.5 Comparisons of proof assistants

- Wiedijk's list of 100 theorems counts how many each system has: Lean 100, HOL Light 99,
  Isabelle 95, Rocq 80, on 16 November 2026 [L].
- "The Seventeen Provers of the World" gives one theorem in 17 systems [L].
- A survey of more than 40 theorem provers compares them by logic, library, automation and
  field of use (Nawaz and others, 2019) [S].
- Persons proved Tarjan's algorithm in Why3, Coq and Isabelle, and compared the three proofs
  [L].
- The POPLmark challenge compares proof assistants on the theory of programming languages [M].

Each comparison is made by persons, for a whole system or for one theorem. None gives an answer
for a new problem.

### 4.6 An agent in more than one proof assistant

- COPRA uses one search loop for Lean and Coq, with one prompt for each [L].
- ProofWala uses one record of a proof step for Lean and Rocq [L].
- Viennot, Baudart and Lelarge (2026) grow a tool server for an agent in Rocq and then port it:
  "lean-mcp-evolve is a port to Lean of rocq-mcp-evolve, with the exact same set of tools." In
  Rocq the server raises one model from .50 to .80. In Lean an existing server is more accurate,
  and the ported one is cheaper [P].
- The NEAR AI agent has one shell tool. The owner ported it to Isabelle [O].

**Reading.** The loop of an agent already works in each proof assistant. The loop is not the
research content of a universal harness. The content is the representation, the gap report and
the choice.

## 5. What is new, and what is not

**Not new.**

- A common representation for closed proof obligations, with a conversion into three proof
  assistants (Why3; NTP4VC).
- The choice of an automatic prover for each problem, and the measures of such a choice.
- An agent loop that runs in more than one proof assistant.
- The fact that the same problems give different rates in different languages.

**New, as far as this survey went.**

- A conversion that is allowed to be incomplete, and that returns what the proof assistant lacks
  as a result. Version 2 of ITPEval narrows this (section 9.1). It leaves out what a proof
  assistant cannot state, and it does not return the reason as a result.
- The choice of the proof assistant for each problem, for a prover that is an agent.
- A representation that also holds open problems. It names concepts, and each library answers
  for itself.
- A measurement that separates the gain of a second proof assistant from the gain of a second
  attempt.

**Why the choice is possible now.** For a person, a change of proof assistant costs months. An
agent writes each of these languages. So the choice of the proof assistant can be made for each
problem.

## 6. Warnings

1. **A table by kind of problem can be enough.** If Lean wins on each problem of mathematics and
   Isabelle on each verification condition, then the choice is a table with two rows, and a
   choice for each problem adds nothing. The harness must be compared with this table.
2. **Three statements can be three problems.** NTP4VC checks its translation by a syntax check
   and by the cross-validation of experts. It has no formal check that the three versions are
   equivalent [P]. A conversion by an agent needs a check of its own (file 10 of the
   definitions, on faithfulness).
3. **The rate of a language is also the rate of a model.** A weak rate in Rocq can come from the
   model and not from Rocq. Each claim must be about the three together.
4. **"Any formal problem" is too wide for one format.** Each field has its own format, and a
   program or a system is not a statement. A front end, for example Why3 or Aeneas, takes it to
   statements. The level of statements over a vocabulary is the one that all proof assistants
   share.
5. **One run for each problem makes the oracle too good** (section 4.4).

## 7. A first measurement that needs no new conversion

This is a proposal of the writer.

Two sets of problems already exist in Lean, Isabelle and Rocq: PutnamBench for mathematics, and
NTP4VC for verification conditions. So the first question can be answered before any
representation is built.

- **The question.** Is there a gain in the choice of the proof assistant, and how large is it?
- **The runs.** One fixed agent, in each of the three proof assistants, on a sample of each set.
  One run for each problem and each proof assistant.
- **The control.** A second run of the same agent in the best proof assistant. It shows what a
  second attempt gains with no change of proof assistant.
- **The numbers.** The rate in each proof assistant. The number of problems that are solved in
  one proof assistant and not in another. The number that a second proof assistant adds, against
  the number that a second attempt adds.
- **The cost.** The runs cost money, so they need the owner's decision.

## 8. Sources, and what was not read

Read by a reader on 12 December 2026.

- NTP4VC: Xu, Luan, Wang, Leang, Wang, Li, Li and Watt, "Neural Theorem Proving for Verification
  Conditions: A Real-World Benchmark", arXiv:2601.18944, version 2 of 28 January 2026. Read word
  for word: the abstract, sections 1 to 7 with Tables 2 to 6, appendices A to F and most of G.
  As a summary only: appendix I, with the overlap of 27 problems. Not read: appendices H, J, K.
  Three small differences between its text and its tables are in the reader's report.
- AlgoVeri: arXiv:2602.09464, version 2. Read word for word to about half of the page. The header
  of Table 2 was damaged in the page; the order of the columns was taken from the abstract.
- PutnamBench: arXiv:2407.11214, version 2. Section 3 and section 4.1 word for word.
- Viennot, Baudart, Lelarge, "Growing an Agent/Prover Interface: Evolutionary Tool Design for
  Cost-Efficient Theorem Proving in Rocq and Lean", arXiv:2609.39544, version 3. The abstract,
  section 4.1 and section 4.3 word for word; the Lean figures of Table 5 as a summary.
- Fang and Xiong, "Trustworthy Software Project Generation: a Case Study with an Interactive
  Theorem Prover", arXiv:2605.26017. The abstract word for word; the rest as a summary.

From search summaries only (each needs a read).

- Where4: Healy, Monahan, Power, "Predicting SMT Solver Performance for Software Verification",
  arXiv:1701.08466.
- TPTP: the pages on Specialist Problem Classes and on SystemOnTPTP, https://tptp.org .
- Hets: Mossakowski, Maeder, Lüttich, "The Heterogeneous Tool Set, Hets", TACAS 2007.
- Math-in-the-Middle: Dehaye and others, CICM 2016, arXiv:1603.06424.
- KELPS: arXiv:2507.08665.
- SATzilla and MachSMT; "Bias in Algorithm Portfolio Performance Evaluation", IJCAI 2016.
- Vericoding: Bursuc and others, arXiv:2509.22908.
- Aeneas: https://github.com/AeneasVerif/aeneas .
- TOOLympics 2019: Bartocci and others, TACAS 2019.
- Nawaz and others, "A Survey on Theorem Provers in Formal Methods", arXiv:1912.03028.
- The Why3 manual, chapter on interactive proof assistants. Survey L read its first page.

Not searched today: the formats of single competitions, for example SV-COMP; OpenMath; the
POPLmark challenge; the VerifyThis competition; work on the choice of a proof assistant by
persons in industry.

## 9. Addendum, 13 December 2026

**Why.** On 13 December 2026 the owner chose the level of the representation: a statement in a
simply typed logic over a vocabulary of named concepts, as in Why3 and NTP4VC. The next decision
is the kinds of problem of the first version. This addendum has the facts for that decision. It
also corrects three statements of 12 December and brings section 7 up to date (section 9.4).

**Method.** Three web searches, one of them extended. Two readers opened two papers again:
version 2 of ITPEval, of which the reader read the whole page, and NTP4VC. The tags are those of
section 1, with one more: **[A]** is arithmetic of the writer on numbers that a reader reported.

### 9.1 ITPEval has a second version [P]

Survey L, and sections 2 and 4.2 above, describe version 1 of July 2026. Version 2 is of
8 December 2026 (Wu, George and Anandkumar, arXiv:2607.19407).

- **Ten proof assistants.** "each statement item has ten prover records and each proof item has
  four." The ten are Lean 4, Rocq, Isabelle/HOL, HOL Light, ACL2, Agda, HOL4, Metamath, Mizar
  and PVS.
- **Eight sources.** The benchmark is described as "covering mathematical statements and
  program-verification problems from eight sources." Table 2 has 2,634 statement items and 74
  proof items.

| Source | Tier | Statement items | What it holds |
|---|---|---|---|
| Babel-formal | A | 15 | Small files of mathematics [L] |
| VERINA | A | 189 | "108 basic and 81 advanced program-verification tasks, each comprising executable code, relevant helpers, preconditions, postconditions" |
| Hundred Theorems | B | 100 | Theorems of Wiedijk's list, from real libraries [L] |
| miniF2F | B | 455 | Competition mathematics |
| PutnamBench | B | 657 | Competition mathematics |
| nTP4VC | B | 597 | "299 verification conditions from program pearls and 298 from real C projects" |
| Logipedia | B | 394 | Not described in the reader's report |
| Thousand Theorems | B | 227 | Not described in the reader's report |

- **The two tiers.** "Tier A contains mostly self-contained formalizations whose
  problem-specific context is supplied locally." "Tier B contains formalizations with
  substantial context inherited from existing libraries and community developments."
- **How the versions were made.** "Missing prover representations were generated by a Codex
  agent using GPT-5.6 Sol, with sources prioritized by dataset provenance:". The sources include
  "original Why3 verification conditions for nTP4VC, Lean program specifications for VERINA" and
  "published problems for PutnamBench".
- **How they were checked.** "Each generated artifact was checked using the target prover's
  statement-only policy". "GPT-5.6 Sol reviewed each candidate." A second model examined a part
  of the cases again. Persons reviewed one part only: "The aligned Lean 4, Rocq, Isabelle/HOL,
  and HOL Light material used in the four-prover evaluation was reviewed by humans for semantic
  correspondence." That evaluation has "390 aligned items: 16 Babel-formal, 58 Formalizing 100
  Theorems, and 316 miniF2F." For the rest: "Construction of the ten-prover corpus relies on
  verification and model-based review rather than comprehensive human adjudication."
- **What it does when a proof assistant cannot state an item.** The instructions required
  "preservation of domains, assumptions, conclusions, and program behavior, with unrepresentable
  statements excluded rather than approximated." "92 ACL2 artifacts were blocked. Of the latter,
  79 involved statements that ordinary ACL2 could not faithfully represent;". "The ten-way
  intersection excludes 59 candidates: 1 Babel, 33 miniF2F, 17 Putnam, 3 nTP4VC, and 5 Thousand
  Theorems items."
- **The rate of an agent for the statement.** The best agent, Claude Code with Opus, over all
  targets (Table 3): 93.6 % overall, 89.1 % on Babel-formal, 63.5 % on Hundred Theorems, 99.3 %
  on miniF2F. With HOL Light as the target (Table 6): 1,059 of 1,170, which is 90.5 %. The
  direction matters inside one family of logic: "Codex verifies 81.54% of Isabelle ↦ HOL Light
  tasks, compared with 98.46% in reverse, although both systems use HOL". The authors: "shared
  logical foundations alone do not reliably predict translation difficulty."
- **The data.** "Data: jiayi005/ITPEval", https://huggingface.co/datasets/jiayi005/ITPEval .
  "Code: lean-dojo/ITPEval", https://github.com/lean-dojo/ITPEval . The paper states no licence
  for the data.
- **One difference inside the paper.** Table 2 gives 15 statement items for Babel-formal, and
  Section 4 gives 16.

**Reading.**

1. **A statement that an agent converts is now mostly accepted by the target.** The figure of
   12 December, 15.2 % for files that depend on a real library, is from version 1 and is for one
   attempt of a model. An agent that runs the proof assistant reaches 63.5 % on the theorems
   from real libraries. "Accepted by the target" is not "the same problem". The paper checks
   that with models, and with persons for 390 items.
2. **A conversion that is allowed to be incomplete is no longer wholly new.** ITPEval converts
   one problem into ten proof assistants and leaves out what a proof assistant cannot state. It
   counts what it left out. It does not keep the reason as data for a later step, and nothing
   uses it for a choice.
3. **ITPEval has no common representation.** The source of each conversion is what the data set
   has: the Why3 condition, the Lean specification, or the published text.
4. **ITPEval measures translation. It does not run a prover on one problem in several proof
   assistants, and it does not choose.** The reader found no such table. So the measurement of
   section 7 is still open. The statements for it now exist in more than three proof assistants,
   and for a third kind of problem: programs with contracts (VERINA).
5. **The tiers are near the closed and open problems of section 3, with one difference.**
   ITPEval puts nTP4VC in tier B. So a verification condition is not fully closed. It carries
   the facts of its program, and it takes its theories, for example integers, sequences and the
   model of memory, from the library of each proof assistant.
6. **The work is recent and it grows fast.** It had four proof assistants and three sources in
   July, and it has ten and eight in December. A run of provers on its data is a probable next
   step of its authors. This is a guess of the writer.

### 9.2 NTP4VC, read again [P]

- **The data.** "It is available at: https://github.com/xqyww123/NTP4VC". "All the VCs in the
  benchmark are drawn from open-sourced verification projects." The licence of the data was read
  as a summary only.
- **The groups (Table 2).** Pearls of programs, 300 conditions: Algorithm 55, Data Structure 73,
  Calculation 66, Engineering 54, Competition 52. Real C verification, 300 conditions: Function
  81, Loop 81, Memory 74, Invalid Arg. 64.
- **The real C code (Table 3).** Contiki linked list 78, Contiki memory allocator 21, C++ STL
  53, X.509 parser 9, Linux scheduler SWB 24, Linux library functions 85, kLIBC string/stdio 14,
  Paparazzi math lib 16.
- **The operations (Table 4).** One condition can have several. Integer arithmetic 578,
  non-linear arithmetic 118, floating-point arithmetic 18, list or sequence 202, set, map or bag
  59, tree, string or matrix 26, memory 297, custom datatype 247.
- **No comparison of the proof assistants problem by problem.** The paper does not count the
  conditions that one proof assistant solves and another does not. It gives no reason why
  Isabelle is ahead. Its one sentence on a cause is about hammers: "the classical reasoning
  techniques underlying hammers, such as SMT solvers and ATP provers, have been optimized for
  industrial verification scenarios".
- **Limits of the conversion, read as a summary only.** Isabelle does not support datatypes that
  are not uniform, and the conditions with such datatypes were left out. The termination check
  of a recursive function can fail in Isabelle and in Rocq, and then an axiom is added. Isabelle
  does not support one form of pattern matching. These are three examples of what a gap report
  at the chosen level will hold.
- **Table 5 in full.** Rates in per cent for 1, 4 and 8 attempts. A dash means "not run".

| Prover | Lean | Rocq | Isabelle |
|---|---|---|---|
| GPT-o4-mini-high, 1 attempt | 0.50 | 0.00 | 1.17 |
| DeepSeek-V3.1 | 0.50, 1.00, 1.67 | 0.50, 2.67, 3.17 | 1.34, 4.32, 6.25 |
| Qwen3-32B | 0.33, 0.83, 1.17 | 0.33, 1.17, 1.67 | 0.74, 2.53, 3.42 |
| Qwen3-235B-A22B | 0.67, 1.00, 1.00 | 0.83, 2.17, 3.33 | 1.19, 2.08, 3.13 |
| K2-think | 0.00, 0.00, 0.00 | 0.67, 0.67, 0.67 | 0.00, 0.00, 0.00 |
| Goedel-Prover-V2-32B | 0.50, 1.17, 2.17 | – | – |
| DeepSeek-Prover-V2-671B | 1.67, 2.17, 3.00 | – | – |
| Minilang | – | – | 2.08, 7.29, 11.46 |
| Hammer, 1 attempt | – | CoqHammer 5.67 | Sledgehammer 18.00 |

**Three points on the numbers [A].** The paper does not state the number of problems behind
each column, and it does not say how the totals of Table 6 are computed.

1. **The hammers.** Table 6 gives 114 of 600 for the hammers. Sledgehammer alone has 18.00 %,
   which is 108 of 600, and CoqHammer has 5.67 %, which is 34. If 114 is the union of the two,
   then CoqHammer solves 6 conditions that Sledgehammer does not solve, and 28 that it also
   solves. For the hammers, the second proof assistant then adds 1 percentage point.
2. **The Isabelle rates of the models.** Each of the twelve rates of DeepSeek-V3.1, the two
   Qwen3 models and Minilang in Isabelle is an exact fraction of 672, and none is a fraction of
   600. For example 1.34 % is 9/672, 6.25 % is 42/672 and 11.46 % is 77/672. Each rate in Lean
   and in Rocq is a fraction of 600. So the Isabelle runs of the models have another number of
   problems, or another count of goals. The comparison of one model across the three proof
   assistants is not exact until this is read in the paper or asked of the authors. The two
   hammers are both on 600.
3. **The total of the models.** Table 6 gives 34 of 600 for the models together. Minilang alone
   has 11.46 % at eight attempts, which is more. So 34 is not the union of all models at eight
   attempts. It can be a total at one attempt; the paper does not say.

Survey S (`papers/survey-S-results-2026-12-13.md`) read the files of the data of NTP4VC. It
reports that the rule file for Rocq exchanges the quotient and the remainder of the division of
the language C, with the conditions and the library axiom that this reaches.

### 9.3 The kinds of problem in formal methods

- **The competitions [S].** TOOLympics 2019 presented 16 competitions: CASC, CHC-COMP, CoCo,
  CRV, MCC, QComp, REC, RERS, Rodeo (planned), SAT, SL-COMP, SMT-COMP, SV-COMP, termCOMP,
  Test-Comp and VerifyThis. Their subjects [M]: automatic theorem proving, constrained Horn
  clauses, confluence, runtime verification, model checking, quantitative verification,
  rewriting, reactive systems, satisfiability, separation logic, satisfiability modulo theories,
  software verification, termination, generation of tests, and program verification by persons
  with tools. Each has its own format.
- **A set at the chosen level [S].** TIP, "Tons of Inductive Problems" (CICM 2015), had 340
  problems in 2015 on functional programs. Its format is SMT-LIB with algebraic datatypes and
  higher-order functions. Its tool converts a problem to WhyML, to SMT-LIB for CVC4, to Isabelle
  and to Haskell. The problems are small.
- **Outside mathematics and verification conditions [S].** One extended search for the same
  problems in Lean, Isabelle and Rocq found NTP4VC and ITPEval only. It found no such set for
  protocols, for transition systems or for the theory of programming languages. LeanDY
  (arXiv:2607.03406) verifies protocols in Lean only.

**Reading.** A problem reaches the chosen level by one of five routes.

| Route to a statement over a vocabulary | Example | The same problems in Lean, Isabelle and Rocq |
|---|---|---|
| 1. It is a statement already | Competition mathematics | PutnamBench; miniF2F |
| 2. A tool derives statements from a program and its specification | Verification conditions | NTP4VC |
| 3. The program is written as functions of the logic, and the statement is its contract | VERINA; AlgoVeri; TIP | VERINA through ITPEval, made by an agent; the paper states no review by persons |
| 4. A person first writes a model of a system | Protocols; hardware; the semantics of a language | None found |
| 5. The answer is more than a proof | A program, an invariant or a counterexample to find | Not a statement |

Survey R (`papers/survey-R-results-2026-12-13.md`) is the research on route 3. It notes that
only the Lean part of AlgoVeri is route 3.

### 9.4 Corrections and updates to the text of 12 December

- Sections 2 and 4.2: the figure 15.2 % is for a model with one attempt in version 1 of ITPEval.
  For an agent, see 9.1.
- Section 4.3: the totals 34 and 114, and the Isabelle rates of the models, need the check of
  9.2. The rates of the two hammers stand.
- Section 5: "a conversion that is allowed to be incomplete" is narrowed by 9.1. The gap report
  as a result, the common representation, the choice, and the control for a second attempt stay
  new as far as this survey went.
- Section 7: the statements exist in ten proof assistants (ITPEval, version 2). PutnamBench and
  NTP4VC stay the two sets whose versions in Lean, Isabelle and Rocq were made by their own
  authors.

Sources of the addendum, by search summary only: TOOLympics 2019 (Bartocci and others, TACAS
2019, https://link.springer.com/chapter/10.1007/978-3-030-17502-3_1); TIP (Claessen, Johansson,
Rosén, Smallbone, CICM 2015, https://tip-org.github.io and https://github.com/tip-org/tools).
The authors of TIP are from memory.
