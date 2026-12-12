# Survey P: HOL Light as a language for the thesis

26 November 2026

## 1. The question and the method

**The question.** On 26 November 2026 the owner chose the languages of the proposal: the theory
and its examples for more than two languages, the experiments in Lean and in Isabelle, and the
test of a rule from Lean to Isabelle. The owner then said: "I also want to consider HOL-Light, you
can do a research." So the question is: which part can HOL Light have in the thesis?

- a language of the experiments, with a prover and a reference set;
- a language of the theory and of its examples;
- no part.

**The method.** This is a small survey. It has two sources:

- sections of five earlier surveys of this repository, whose writers read the sources: survey C
  (benchmarks), survey D (verification projects), survey E (mathematics projects), survey J
  (automation of decomposition) and survey K (experiments on decomposition);
- ten web searches on 26 November 2026. The writer read the summaries of the search results only.
  The writer opened no paper today.

**Tags.** **[C]**, **[D]**, **[E]**, **[J]**, **[K]** from that survey. **[S]** from the summary
of a search result of today; the source was not opened. **[M]** from the memory of the writer;
not checked.

**Limits.** Each [S] and each [M] item needs a read before the proposal cites it. A search that
finds nothing does not show that nothing exists.

## 2. The answer in short

HOL Light is a poor language for the experiments at present. It is a strong language for the
theory and for its examples.

**Why it is poor for the experiments.**

- The method stops at the Putnam level, so it needs Putnam problems in the language. PutnamBench
  has Lean, Isabelle and Rocq, and no HOL Light [C].
- miniF2F, a set of olympiad level, has 165 statements for HOL Light in each of its two parts,
  against 244 for Lean, Metamath and Isabelle [S].
- The one benchmark for language models in HOL Light is s2n-bignum-bench: 2,284 proof obligations
  from verified assembly code. Models with no tools solve at most 6.35 % [D] [S]. This is not
  mathematics of competition level, and it is not a result of an agent.
- The searches found no agent for HOL Light with a published result, and no tool server that is
  confirmed [S]. So the premise of the thesis, that an agent proves Putnam problems, has no
  evidence in HOL Light.

**Why it is strong for the theory.**

1. HOL Light and Isabelle/HOL have the same kind of logic, and different libraries and proof
   languages [M]. So this pair changes the range of the context and keeps the definition of the
   language. Rocq has the same part against Lean.
2. Programs translate whole libraries of HOL Light into other proof assistants, lemma by lemma:
   into Isabelle/HOL [S] and into Rocq [S]. So the same decomposition exists in two or three
   languages, with tens of thousands of lemmas, and no person had to move it.
3. Flyspeck, the formal proof of the Kepler conjecture, is a large development that persons
   decomposed between two proof assistants, HOL Light and Isabelle, from a written plan [E].
4. The analysis of decompositions by a program, with no language model, has its longest record
   in HOL Light: lemma mining on the graph of inferences [J] [K].

**Recommendation.** Add HOL Light as a language of the theory and of its examples. Do not plan a
prover in HOL Light. Name it, with Rocq, as a further test if time permits.

## 3. The details

### 3.1 The language and its library

- HOL Light is a proof assistant for classical higher-order logic, with a small kernel. A proof
  is a program in OCaml that applies tactics [M].
- Isabelle/HOL has the same kind of logic. It adds type classes, and a structured proof language
  in which the steps of a proof are written as statements [M].
- The size of the library depends on the count: 2,199 definitions and 29,462 theorems in the
  HOList data set of 2019; 34,259 theorems, or 46,624 theorems that are proved with the function
  `prove`, in a paper of 2026 [S].
- A consequence for the conversion of file 06 [M]: in HOL Light the decomposition at the level of
  lemmas is clear, because each lemma is one call of `prove`. The decomposition inside a proof is
  less clear than in Isabelle, because a tactic script does not write its intermediate statements.

### 3.2 Reference sets and provers

| Set | Size for HOL Light | Level | Result of a language model | Tag |
|---|---|---|---|---|
| PutnamBench | None | Putnam | None | [C] |
| miniF2F | 165 in each part, in version 1; a later version is not complete for HOL Light | Olympiad | Not found | [S] |
| HOList | The theorems of three parts of the library, 29,462 | Library lemmas | DeepHOL, 2019; a system with a trained network, not an agent | [S] |
| s2n-bignum-bench | 2,284 obligations (2,301 in a later list) | Verified assembly code | At most 6.35 % with no tools | [D] [S] |

Reports of work with agents in HOL Light exist, with no rate: a paper on a formalisation of
topology in Isabelle says that Harrison is "carrying out autoformalizations in HOL Light" with a
similar method, and a commit to HOL Light holds a translation of textbook proofs by a language
model [S].

### 3.3 Translations of the library by a program

| From HOL Light to | Work | What was translated | Tag |
|---|---|---|---|
| Isabelle/HOL | Kaliszyk and Krauss, "Scalable LCF-style proof translation", 2013 | The standard library, and Flyspeck "in a few hours". The Isabelle side is in the Isabelle distribution, in `src/HOL/Import`. A later report repeats the method for a newer HOL Light | [S] |
| Rocq | Blanqui, the tool hol2dk; Blanqui and Gontard, "Aligning HOL-Light and Rocq libraries formally", 2026 | The Multivariate library, more than 20,000 theorems. The types of HOL Light are mapped to the types of the Rocq standard library | [S] |
| HOL4 | Gauthier and Kaliszyk, "Sharing HOL4 and HOL Light proof knowledge", 2015 | Concepts of the two libraries are matched, and lemmas of one help a prover in the other (40 % against 30 %, survey L) | in `local/to-read.md` |

The state of the import in the present Isabelle release was not found.

### 3.4 Flyspeck

From survey E, section 2.7, which rests on a read of the project's paper by a reader.

- 22 authors; an earlier estimate of "about 20 work-years"; more than 14,000 theorems.
- Four parts that one interface theorem joins:
  `the_nonlinear_inequalities /\ import_tame_classification ==> the_kepler_conjecture`.
- One part is in Isabelle (the classification of tame graphs, by Bauer and Nipkow), and the others
  are in HOL Light. The link between the two is a translation by hand, which the authors call
  "our single greatest vulnerability".
- "the blueprint and the formalization were developed together, with numerous revisions";
  "every new concept comes at a cost: libraries of lemmas must be developed to support each
  concept".
- The inequalities were split into more than 23,000 pieces that run in parallel.

For the thesis, Flyspeck is an example of three things: a decomposition between two languages; a
decomposition with context to build ("every new concept comes at a cost"); and a decomposition
from a written plan.

### 3.5 Analysis by a program, with no language model

- **Lemma mining** (Kaliszyk and Urban; survey J, section 3.2; survey K). The proofs of HOL Light
  and Flyspeck hold "around 1.7 billion" intermediate facts at the level of the kernel. A program
  gives each fact a score from the graph: its uses, its dependencies, its size, and a measure of
  its place in the graph. The best facts are offered to automatic provers as lemmas. The result
  is 21.4 % more proofs on Flyspeck, and 63.1 % to 66.2 % on 1,954 theorems of the core library.
  This is a score of a lemma from a graph, checked by the result of a prover.
- **Premise selection** for HOL Light: HOL(y)Hammer (Kaliszyk and Urban). The searches did not
  give its rate [S].
- **Names carry information.** With the names of variables hidden, a prover on HOList falls from
  49.95 % to 37.36 % (survey K).
- **Measures of the structure of a library** on Flyspeck, Isabelle and Mizar (Aspinall and
  Kaliszyk, 2016; survey K). The authors found no clear relation between their measures and the
  effort of a proof.

### 3.6 Tools for an agent

- HOL Light runs inside an OCaml session [M]. HOList has an instrumented version with an
  interface to check proofs [S].
- A web page of 2026 claims a server for HOL Light with the Model Context Protocol. The search
  result itself warns that the page is advertising and that its parts could not be verified [S].
- For HOL4, a small server exists that is marked as experimental [S].
- So a fixed open prover for HOL Light would need a new tool server, of the kind that the owner
  built for Isabelle.

## 4. What it means for the thesis

**The part that HOL Light can have.**

| Part | Fit | Reason |
|---|---|---|
| A language of the experiments | Poor | No Putnam reference, no agent with a result, no tool server |
| A check of the conversion and of the abstraction (objective O1) | Good | A translated library is a pair of developments that have the same decomposition by construction. The two conversions must give equal graphs. A difference is a fault of the conversion or of the abstraction |
| A separation of the two sources of difference | Good | HOL Light against Isabelle/HOL keeps the logic and changes the library. Lean against Rocq does the same on the other side |
| A source of examples | Good | Flyspeck: a decomposition between two languages, with context to build |
| A source of methods without a language model | Good | Lemma mining gives a score of a lemma from a graph, checked against a prover |

**Two cautions.**

1. A translated library has the same decomposition because a program copied it. It tests our
   conversion. It does not test whether a rule of choice holds in a second language, because
   nobody chose the decomposition again. That test stays with Lean and Isabelle.
2. A translated library is not written as a user of the second language writes. Its lemmas have
   the form of the first language.

**A point for the proposal.** With the translated libraries, objective O1 has pairs at a scale of
more than 20,000 lemmas. The proposal draft has 58 theorems (ITPEval) and one algorithm (Tarjan).

## 5. Not covered, and not verified

- No paper was opened today. Read first: Kaliszyk and Krauss (2013), then Blanqui and Gontard
  (2026), then the paper on lemma mining.
- The relation between the logics of HOL Light and Isabelle/HOL is from memory.
- Whether the import of HOL Light works in the present Isabelle release.
- The rate of HOL(y)Hammer on Flyspeck.
- The number of HOL Light statements in the later version of miniF2F.
- Whether an agent for HOL Light has a published rate. The searches found reports of work and no
  number.
- HOL4 was not surveyed. TacticToe, which our surveys use, is for HOL4.

## 6. Sources

| Source | Link | Tag |
|---|---|---|
| s2n-bignum-bench, 2026 | https://arxiv.org/abs/2603.14628 | [D] [S] |
| HOList, 2019 | https://arxiv.org/pdf/1904.03241 | [S] |
| miniF2F, 2021, and its repository | https://arxiv.org/abs/2109.00110 | [S] |
| Kaliszyk and Krauss, Scalable LCF-style proof translation, 2013 | https://www21.in.tum.de/~krauss/publication/2013-scalable-translation | [S] |
| hol2dk | https://github.com/Alidra/hol2dk | [S] |
| Blanqui and Gontard, Aligning HOL-Light and Rocq libraries formally, 2026 | https://arxiv.org/pdf/2609.24598 | [S] |
| Gauthier and Kaliszyk, Sharing HOL4 and HOL Light proof knowledge, 2015 | https://arxiv.org/pdf/1509.03527 | in `local/to-read.md` |
| Hales and others, A formal proof of the Kepler conjecture | https://arxiv.org/abs/1501.02155 | [E] |
| Kaliszyk and Urban, Learning-assisted theorem proving with millions of lemmas | https://arxiv.org/pdf/1402.3578 | [J] [K] |
| Kaliszyk and Urban, Learning-assisted automated reasoning with Flyspeck | https://arxiv.org/pdf/1211.7012 | [S] |
| Munkres' General Topology Autoformalized in Isabelle/HOL, 2026 (the remark on HOL Light) | https://arxiv.org/html/2604.07455 | [S] |
| A page that claims a server for HOL Light (advertising; not verified) | https://sota.io/blog/hol-light-mcp-server-formal-verification-claude | [S] |
