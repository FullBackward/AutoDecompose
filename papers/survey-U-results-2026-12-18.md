# Survey U: a tool for one problem, with a person who reviews the decomposition

18 December 2026.

## 1. The question and the method

**The question.** On 18 December 2026 the owner gave the harness a new form. In the owner's
words (dictated): "this harness is designed to taking a problem and it produce a decomposition.
It's not a full automatic process that run a benchmark or something. It's about solving a
specific problem." The decomposition "is being presented to the user", who checks it and can
change it, "because this have to be checked by the person who gave out the problem and the
statement". The user then selects the model, says whether to "maximize parallel working" or to
"limit the maximum number of agents", sets "stopping conditions" on tokens and on time, and
sets "the maximum number of retries". The owner asked for research and a framing. The survey
asks five things.

1. What does this repository hold already for this form?
2. Who can check that a formal statement says what a person wants?
3. Does a system exist in which a person reviews a decomposition before agents prove it?
4. How is a whole repository split for verification?
5. What is known about the order of the work, the number of workers, and wasted work?

**The method.** This is a small survey. It has three sources.

- The files of this repository: the definitions, and surveys E, K and M.
- Five web searches on 18 December 2026. The writer read the summaries of the results only.
- One reader, which is an agent that fetches a page and reports quotations. It opened seven
  papers.

**Tags.**

- **[P]** the reader opened the source on 18 December 2026 and reported the words or the
  numbers. A point that the reader gave as its own summary has the words "as a summary".
- **[S]** from the summary of a search result. The source was not opened.
- **[D]** from the definitions of this repository, with the number of the file.
- **[E]**, **[K]** and **[M]** from survey E, survey K and survey M of this repository.
- **[W]** a derivation of the writer. Not from a source.

**Limits.** A search that finds nothing does not show that nothing exists. This holds most for
question 3. Each [S] item needs a read before a document cites it.

## 2. The answer in short

- **The repository defines most parts of this form already.** The decomposition, the proposed
  decomposition, the budget, the stopping rule, the worker and the limit on the speed-up are in
  the definitions [D]. The new parts are the review by a person, the user's own limits on the
  run, and a program as the problem.
- **Only the person can check the root.** One position paper of 2026 says: "there is no oracle
  for specification correctness other than the user" [P]. Tools can lower the effort of that
  check. They cannot remove it.
- **The person does not need to check each child.** A child must be true and the children must
  give the parent. A proof checker and a search for a counterexample decide these [D10, E].
  Five works show faults that pass the check "the children give the parent", and each fault has
  a test that a program can run [M].
- **One search found no system with a review by a person before the agents prove.** The nearest
  systems review a decomposition with a language model [S, P].
- **For a whole repository, existing systems split by function.** They follow the graph of
  calls, and each function with its specification is one task [P].
- **More workers buy time and can waste tokens.** With a limit on the workers, the order of
  the work matters. A first model gives the order: begin with the part that is most likely to
  fail for each unit of cost [W].

## 3. What the repository holds already

| Part of the owner's form | Term of the repository | File |
|---|---|---|
| "Formal statements", and "our formal statement abstraction" | Statement, environment; conversion; abstraction | D00, D05, D06 |
| "We decompose" | To decompose; proposed decomposition; decomposition with a checked justification | D01 |
| A choice among several decompositions, with new attempts | The procedure of choice | D12 |
| "Distribute each subproblem to an agent" | Worker; prover | D07, D09 |
| "Select the model" | A prover is the model, the harness, its tools and the checker together | D07 |
| A limit on tokens or on time, after which a part "count as failed" | Budget; the state "open" | D07 |
| "Maximize parallel working", or a limit on the number of agents | Work, longest chain, finish time with k workers | D09 |
| Where to stop the decomposition | The stopping rule at the reach of the prover | D07, D12 |
| The check of the statement by the person | Faithful; the audit set | D10 |

**Facts of the earlier surveys that bear on the form.**

- **Faults that pass the check [M].** A child has its own conclusion as an assumption. An
  assumption with no proof hides behind a name. A child says the same as the parent in other
  words. A parent is proved with an added assumption. A lemma is replaced by a stronger false
  statement. A child is declared and not necessary. Survey M, section 6.4, gives one test by a
  program for each.
- **Persons and agents do different work [M].** "Agents fill holes. Humans change the structure
  near the holes."
- **A warning [M].** "In three independent comparisons, a plain agent loop is level with a
  harness or better."
- **Frozen statements [M].** Frozen statements with one separate region of text for each agent
  gave zero merge conflicts in 135 pull requests.
- **What to score [E].** "Score decomposition correctness as true + well-typed + sufficient for
  the parent; require faithfulness only at the root" and at milestones.
- **Waste in a large run [E].** A run with about 30,000 agents "spent about half its input
  tokens on aborted agents".
- **Persons change statements while they prove [K].** In a study of one month of work in Coq,
  209 of 279 proof sessions went back to change an earlier definition or command.
- **No measurement of the interactive case [K].** The authors of one study with a perfect
  decomposition say that their results "do not indicate how an interactive, semi-automated
  approach may perform".

## 4. Who can check that a statement says what a person wants

- **The position [P].** Lahiri (2026): "there is no oracle for specification correctness other
  than the user". An earlier paper of the same author (2024): "there is no algorithmic way of
  ensuring the correctness of the user-intent formalization for programs".
- **A program can agree with a wrong specification [P].** A framework can let the code "only
  satisfy a vacuous specification (such as ensures true)", and then "it relies completely on a
  human to ensure that the specification matches the intent".
- **Help for the person, with tests [P].** A specification is checked against tests of input
  and output. It is correct when it agrees with each test. Its completeness is the share of
  changed outputs that it rejects. The position paper reports that such measures "found three
  mislabeled and two inconsistent specifications", "all missed by human labeling".
- **Help for the person, with examples [P].** In a study with 15 developers, "developers
  correctly evaluated AI-generated code roughly twice as often" with a tool that shows tests.
- **A check with no person [P].** One paper of 2026 lets a model write the intent in two formal
  languages, and "we accept a specification only if a solver proves the two formalizations
  equivalent". Its accepted specifications reject 98.6 % and 96.2 % of faulty programs on two
  sets. It accepts fewer tasks than other methods, as a summary of the reader.

**Reading.** The owner's reason for the review agrees with this work. The check by the person
is necessary at the root: the statement of a theorem, or the specification of a program. The
work also shows what the tool can give the person for it: examples, tests, and a second
formalisation to compare.

## 5. A person in the loop of a decomposition

- **The search [S].** One search for a system in which a person reviews or edits the lemmas
  before agents prove them found none.
- **A review by a model [P].** In LEAP (2026), "an LLM reviewer assesses the quality of the
  decomposition", and it looks at "whether the subgoals are relevant to the parent goal, make
  the problem easier". The Lean compiler checks that a sketch is "syntactically valid and
  type-correct". With the reviewer one problem was solved in two attempts, and without it the
  agent failed after eight, as a summary of the reader.
- **A choice by a measure of difficulty.** Quarry (2026) lets a model propose a maximum of 8
  decompositions, lets Rocq check each one, and takes the one whose hardest part has the lowest
  score. This is in `local/core-papers.md`, from a read of the paper.
- **Other systems of 2026 [S].** Isabellm, Mechanic and Prover Agent decompose with no person.

**Reading.** The review by a person before the run seems to be new for a decomposition. The
checks that a program can make are known, and the repository lists them.

## 6. A whole repository

- **FM-Agent (2026) [P].** It "derives the specification of a function from how its callers
  expect the function to behave". "Each function is processed after the specifications of all
  its callers are generated." It reports systems of "up to 143k LoC" and "522 newly discovered
  bugs". As a summary of the reader: it orders the functions by the graph of calls, a full run
  takes about 2 days and 3.4 billion tokens, it uses no interactive prover, and it lists no
  review of the specifications by a person.
- **RVBench (2025) [P].** "755 proof completion tasks across 337 modules and 3,464 functions"
  from four projects in Verus. Each task is one function whose proof lines are hidden. The
  paper names "extensive codebase sizes, intricate cross-module dependencies" as the
  difficulty. Its rates on this set are near 20 %, as a summary of the reader.
- **Others [S].** AutoSpec+ uses "proof-aware decomposition" by static analysis so that the
  contracts and the loop invariants of several functions agree. Vero is a set of tasks in a Lean
  project with several modules.

**Reading.** For a program the first decomposition comes from the program. A function with its
specification is one part, and the graph of calls gives the links. The parts that the owner's
theory adds come after: a condition that a prover cannot prove gets children.

## 7. Workers, budgets and wasted work

**What the definitions give [D09].** With the work W and the longest chain L, k workers cannot
finish before the larger of W/k and L, and a simple schedule finishes in at most W/k + L.

**The longest chain is short when the statements are frozen [D09].** The proof of a statement
uses the statements of its children and never their proofs. So each part of a checked
decomposition can be proved at the same time as the others. A chain comes from another cause:
a part fails, and it must be decomposed again.

**A first model for the order, when the workers are limited [W].** Take a decomposition whose
parts are all necessary. One worker tries the parts one after the other and stops at the first
part that fails, because the decomposition has then failed. Part i costs c_i to try and fails
with probability q_i. To try part i before part j costs less on average when

> c_i + (1 − q_i) c_j ≤ c_j + (1 − q_j) c_i, that is, when q_i / c_i ≥ q_j / c_j.

So the first part to try is the one that is most likely to fail for each unit of cost. The
model assumes that the parts fail independently and that the probabilities are known. The owner
withdrew a rule with the first assumption on 26 November 2026 [D12], and the second is the
estimate that the thesis must give [D07]. So this is a first model and not a result.

**The same question in earlier work [S].** Simon and Kadane (1975) derive the best order for a
search in which any solution is enough. Later work says that the best search of a tree with
"and" and "or" nodes needs a strategy that changes during the search (Geiger and Barnett,
1991), and that a natural rule can be very bad for deep trees (a paper of AAAI 2002).

**More workers [W].** When all parts start at once, the finish time is the smallest. If one
part then fails, the tokens of the other parts are spent for nothing. So the owner's two
choices are the two ends of one scale: the shortest time, or the lowest expected spend.

**Measurements of waste [P, S].** One paper measures "tokens consumed by agents that ultimately
failed". In its one example, "Each dead agent had consumed approximately 45 000 tokens before
failing" [P]. Other papers of 2026 propose a shared graph of tasks, and a choice between a
sequential and a parallel strategy from the structure of the task [S]. One search found no
proof of a best limit on the workers under a budget of tokens [S].

## 8. Reading for the harness

This section is the reading of the writer. The owner has decided nothing here.

1. **The review has two parts, and only one needs the person.** The root is the person's. The
   children are the program's: the checker for the justification, a search for a counterexample
   for each child, and the tests of survey M. A change by the person returns to these checks.
2. **A tool for one problem still needs a measure.** The warning of survey M stands: a plain
   agent can be level with a harness. The form must say what the person gains: fewer failed
   attempts, a result that the person understands, or a cost that the person can limit.
3. **For a program the tool has two layers of decomposition.** The first is the structure of
   the program, which the verification tool gives. The second is the owner's: children for a
   condition that is outside the reach of the prover.
4. **The user's limits are the terms of the definitions.** A limit on the workers is k. A
   limit on tokens or time is the budget. A limit on retries is a number of runs of one prover
   on one statement.

## 9. Sources

**Papers that the reader opened [P].**

- Lahiri, "Intent Formalization: A Grand Challenge for Reliable Coding in the Age of AI
  Agents", arXiv:2603.17150, 17 March 2026.
- Lahiri, "Evaluating LLM-driven User-Intent Formalization for Verification-Aware Languages",
  arXiv:2406.09757, version 2 of 15 October 2024.
- Dai, Liu, Jia, Li, Zhang, Mechtaev, "Validating Autoformalized Specifications via
  Contrapuntal Languages", arXiv:2610.30059, October 2026.
- Ding, Wang, Chen, "FM-Agent: Scaling Formal Methods to Large Systems via LLM-Based
  Hoare-Style Reasoning", arXiv:2604.11556, version 2 of 18 June 2026.
- Zhong, Si, "Towards Repository-Level Program Verification with Large Language Models",
  arXiv:2509.25197, 2025.
- Kung and others, "LEAP: Supercharging LLMs for Formal Mathematics with Agentic Frameworks",
  arXiv:2606.03303, version 3 of 12 November 2026. Section 2.5 only.
- Agyemang and others, "HiveMind: OS-Inspired Scheduling for Concurrent LLM Agent Workloads",
  arXiv:2604.17111, 18 April 2026. The abstract and section 5.5.

**From search summaries only [S].**

- Simon, Kadane, "Optimal Problem-Solving Search: All-or-None Solutions", Artificial
  Intelligence 6, 1975, pages 235 to 247.
- Barnett, "Optimal Searches From AND and OR Nodes", IJCAI 1983,
  https://ijcai.org/proceedings/1983/191 .
- Geiger, Barnett, a paper of 1991 on the best search of trees with "and" and "or" nodes; and
  a paper of AAAI 2002 on the same subject. The titles were not seen.
- Isabellm, Mechanic (arXiv:2603.24465, which survey M holds), Prover Agent (arXiv:2506.19923).
- AutoSpec+ (a demo paper of ACL 2026); Vero (https://rdi.berkeley.edu/blog/vero).
- SquidAgent (arXiv:2610.08647), and two other papers of 2026 on a shared graph of tasks and
  on the choice of a strategy. Their identifiers were not confirmed.

**From this repository.** The definitions, files 00, 01, 05, 06, 07, 09, 10 and 12; survey E
(`docs/research/survey-E-mathematics-projects-2026-11-11.md`); survey K
(`docs/research/survey-K-decomposition-experiments-2026-11-15.md`); survey M
(`papers/survey-M-results-2026-11-21.md`); `local/core-papers.md` for Quarry.
