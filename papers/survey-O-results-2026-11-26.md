# Survey O: how other works measure a prover and its capability

26 November 2026

## 1. The question and the method

**The question.** The thesis has a stopping rule: a decomposition stops at a statement that is
inside the reach of the prover. The owner asked, on 26 November 2026: "how do other works measure
such prover, and their capability?" This has two parts:

1. How do other works measure the capability of a prover? This is our "reach".
2. How do other works say, before a run, whether a prover can prove a statement? This is our
   "description of the reach", and the owner's question "what kind of statement is a putnam level
   statement?"

**The method.** This is a small survey. It has two sources:

- three sections of two earlier surveys of this repository, whose writers read the sources:
  survey C of 10 November (sections 2 and 4) and survey K of 15 November (section 2.1);
- seven web searches on 26 November 2026. The writer read the summaries of the search results
  only. The writer opened no paper today.

**Tags.** **[C]** from survey C. **[K]** from survey K. **[S]** from the summary of a search
result of today; the paper was not opened. **[M]** from the memory of the writer; not checked.

**Limits.** Each [S] item needs a read before the proposal cites it. A search that finds nothing
does not show that nothing exists.

## 2. The answer in short

- Other works measure the capability of a prover in seven ways (section 3). The most common way is
  a rate of success on a fixed set of problems, at a budget.
- The level of a set of problems is given by its source: an olympiad, the Putnam competition, a
  graduate examination. No work that this survey found says by properties what a statement of
  Putnam level is. The owner's question is open, as far as this small search can show.
- One theory defines the quantity behind our reach: the "statistical provability" of Sonoda,
  Akiyama and Uezato (2026) [S]. The thesis should adopt it and cite it.
- One method fits a boundary of capability from a property of the task: the time horizon of METR
  (2025) [S]. No search result applies it to formal proofs.
- Three warnings for the thesis are in section 4.

## 3. The ways to measure

| # | Way | What it gives | Needs a run of this prover? |
|---|---|---|---|
| 1 | A rate on a fixed set, at a budget | One number for a prover and a set | yes |
| 2 | A ladder of sets, each with a level from its source | The highest set on which the prover does well | yes |
| 3 | The cost for each solved problem | A second number beside the rate | yes |
| 4 | A difficulty for each problem, computed from the results of many provers | A scale for problems and for provers | no, but it needs runs of other provers on the same problem |
| 5 | A time horizon: the human time at which the agent succeeds half the time | One number for a prover; a fitted curve | no, after the fit; it needs the human time of the task |
| 6 | A property of the known proof | A sign of difficulty | no, but it needs a known proof |
| 7 | A prediction by a model | An estimate for one statement or one proof state | no |
| 8 | A theory of the probability of success | A definition, without a measurement | not applicable |

### 3.1 A rate on a fixed set, at a budget

This is the standard. The budget is stated in the unit of each system, and the units differ.
Examples from the PutnamBench leaderboard [C]:

| Unit of budget | Example |
|---|---|
| Samples | DeepSeek-Prover-V2, "pass@1024"; Goedel-Prover-V2, "pass@184" |
| Calls of a model | Hilbert: 1,840 on average, 60,893 at most |
| Days of a graphics processor | Seed-Prover 1.5: 10 for each problem |
| Dollars, with a limit | Aleph: $74 on average, $1,468 at most |
| Calls of a tool | Ax-Prover: 100 |
| Tokens | Leanstral 1.5: 4 million for each problem |
| Minutes | Midas Prover: 31 on average |

- One benchmark paper of 2026 (CAM-Bench) says that a count of samples is a poor fit for an agent
  that searches with feedback from the compiler [S].
- Defective statements change a rate in both directions [C]. Aleph found counterexamples to 15
  statements of PutnamBench. The Isabelle entry with all 640 problems has the note "130 requires
  formalization fixes". An audit of five benchmarks certified 398 defects.

### 3.2 A ladder of sets

Each set has a level that comes from its source. The figures are from survey C unless a tag says
otherwise.

| Set | Level, by its source | Best published results, late 2026 |
|---|---|---|
| miniF2F | Olympiad and school competitions | 243 of 244, and 244 of 244 |
| PutnamBench, Lean | Undergraduate competition | 672 of 672, by several systems |
| FATE-H | Graduate algebra | 80 % (Seed-Prover 1.5) |
| FATE-X | Above a PhD qualifying examination | 33 % (Seed-Prover 1.5); 90 of 100 (h1, at $38 for each problem) |
| FormalProofBench | Graduate | 33.5 % |
| Formal Conjectures, solved set | Research, already solved | 78 of 100 (h1) |
| Formal Conjectures, open set | Research, open | 0 for all systems |
| FrontierMath Erdős | Open conjectures | 3 of 68 |

- The FATE paper says that FATE-X is the first formal set whose "formalized content surpasses the
  current scope of Mathlib" [S]. So the highest level is defined in part by the context, not only
  by the mathematics.
- The levels move fast. When FATE was published, the best model had at most 3 % on FATE-H and
  0 % on FATE-X, at 64 samples [S]. About one year later the figures are those of the table [C].

### 3.3 The cost for each solved problem

- The cost of a competition problem fell by about three orders of magnitude between the olympiad
  of 2024 and that of 2026 [C].
- The cost inside one set is far from uniform. NEAR AI on PutnamBench: a mean of $0.17, a median
  of $0.04, and $11.18 at most [C].

### 3.4 A difficulty for each problem, from the results of many provers

- Zhang and others (2025), "Psychometric-Based Evaluation for Theorem Proving with Large Language
  Models" [S]. They give each theorem of miniF2F a difficulty and a discrimination, both computed
  from the results of language models. The result is a set with grades, miniF2F-Graded. They
  report that the original levels of miniF2F separate the models poorly, and that their grades
  separate them at each level. With the grades, 23 % of the theorems are enough to evaluate a
  model.
- This way gives a difficulty without any property of the statement. It can be the target that a
  description of the reach must explain.

### 3.5 A time horizon

- METR (2025), "Measuring AI Ability to Complete Long Tasks" [S]. For each agent, a logistic curve
  gives the probability of success as a function of the logarithm of the time that a human expert
  needs for the task. The "50 % time horizon" is the human time at which the curve gives one half.
  The first paper used 170 tasks, mostly from software. The horizon doubled about each seven
  months.
- One search found no formal benchmark that is scored in this way, and no measured human times
  for formal problems [S]. A paper of 2026 from Numina cites the time horizon [S].
- For the thesis this is a method, not a result. Replace the human time by a property of a
  statement, and the same fit gives a boundary of the reach.

### 3.6 A property of the known proof

- Success falls with the length of the human proof wherever it is reported [K]. In RLMEval the
  proofs that models found have 2.5 to 6.0 lines on average, and the human proofs have 16.6.
- LeanHammer uses the number of lines of the human proof, and the number of premises that it
  uses, as signs of difficulty [S].
- The size of the statement alone does not predict the size of the proof [K]:
  - Blanchette and others (2015), on the Archive of Formal Proofs: "proof size cannot be estimated
    based solely on this coarse measure of lemma statement size".
  - Aspinall and Kaliszyk (2016), on Mizar: "there are no clear relationships, and plenty of
    outliers". They add that "Effort prediction in general cannot be feasible" for mathematics.

### 3.7 A prediction by a model

- LeanProgress (2025) predicts the number of proof steps that are left, from the proof state:
  62.5 % correct from the state alone, and 75.8 % with the history of the proof [K]. Its input is
  a proof state, not a statement.
- FVSpec (2026) estimates the difficulty of a task as a prediction: a grader model predicts
  whether an agent can complete the proofs [S].
- Lever and Quarry estimate the price or the difficulty of a subgoal inside a search (earlier
  notes of this repository). Value functions in search provers do the same [M].
- Each of these is fitted or prompted for one language. None states which properties it uses.

### 3.8 A theory of the probability of success

- Sonoda, Akiyama and Uezato (2026), "Why Agentic Theorem Prover Works: A Statistical Provability
  Theory of Mathematical Reasoning Models", ICML 2026 [S]. They model an agent prover as a process
  with a finite number of steps and a verifier. The "statistical provability" is the probability
  that the process reaches a verified proof inside that number of steps. A second form is the
  average over a distribution of problems. They also count the expected number of calls of the
  verifier.
- The search result says that the work is a theory. This repository has their other paper of the
  same month (arXiv 2602.10512), not this one.
- For the thesis: the probability in our definition of the reach is this quantity for one
  statement. The reach is the set of statements for which it is at least p.

## 4. What it means for the thesis

**The reach.** Adopt the probability from Sonoda and others, and cite it. What the thesis adds:
the set, its dependence on the context, and its use as a stopping rule.

**The premise.** It is measured by the first way only: a rate on PutnamBench. The proposal should
say so.

**"Putnam level".** The field names a level by the source of the problems. It gives no description
by properties. The ladder of section 3.2 shows where the provers of late 2026 stop: between the
graduate sets (33 % to 90 %) and the open problems (0 % to 4 %). A test of a description of the
reach needs statements on both sides of the boundary, and those sets have them. PutnamBench alone
has nearly all its statements on one side.

**A method for the description.** Two works give one together:

1. compute a difficulty for each problem from the results of many provers (section 3.4). This is
   the thing to explain;
2. fit a curve of success against a property of the statement and its context (section 3.5), and
   report the two numbers of quality of `definitions/07-cost-and-effectiveness.md`.

**Three warnings.**

1. **The size of a statement is a poor sign.** Two studies found that it does not predict the size
   of the proof (section 3.6). A description of the reach must use the context and what the proof
   must invent.
2. **The units of budget cannot be compared.** Fix one unit for the thesis. Survey E advises
   tokens.
3. **A level is relative to a prover and to a date.** FATE-X went from 0 % to 90 of 100 in about
   a year. So "Putnam level" must be defined as the reach of a named prover, as the thesis does.

## 5. Not covered, and not verified

- No paper was opened today. Read first: Sonoda and others (arXiv 2602.10538), then the paper of
  miniF2F-Graded, then METR.
- Human measures of difficulty for competition problems exist [M]: the place of a problem in the
  paper, the published scores for each problem, and a scale of hardness for olympiad problems. One
  search found no work that relates them to the success of a formal prover.
- Whether the results for each problem of the public PutnamBench runs are available was not
  checked. The saved leaderboard file has totals only.
- The search on the prediction of difficulty was one query. A second query can find more.

## 6. Sources

| Work | Link | Tag |
|---|---|---|
| Sonoda, Akiyama, Uezato, 2026, statistical provability | https://arxiv.org/abs/2602.10538 | [S] |
| METR, 2025, Measuring AI Ability to Complete Long Tasks | https://arxiv.org/abs/2503.14499 | [S] |
| Zhang and others, 2025, psychometric evaluation, miniF2F-Graded | https://arxiv.org/abs/2502.00855 | [S] |
| FATE, 2025, ICLR 2026 | https://arxiv.org/abs/2511.02872 | [S], and [C] for later results |
| FVSpec, 2026 | https://arxiv.org/abs/2606.01008 | [S] |
| LeanHammer, 2025 | https://arxiv.org/abs/2506.07477 | [S] |
| CAM-Bench, 2026 | https://arxiv.org/abs/2605.17255 | [S] |
| LeanProgress, 2025 | https://arxiv.org/abs/2502.17925 | [K] |
| Blanchette and others, 2015 | https://www21.in.tum.de/~nipkow/pubs/cicm15.pdf | [K] |
| Aspinall and Kaliszyk, 2016 | https://ckaliszyk.github.io/d/16/dack-fase16.pdf | [K] |
| PutnamBench leaderboard | https://trishullab.github.io/PutnamBench/leaderboard.html | [C] |
| Survey C, sections 2 and 4 | `docs/research/survey-C-frontier-2026-11-10.md` | |
| Survey K, section 2.1 | `docs/research/survey-K-decomposition-experiments-2026-11-15.md` | |
