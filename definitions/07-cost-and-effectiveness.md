# 07. The cost and the effectiveness of a decomposition

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | The measurement of the success of a decomposition. It uses the graph |
| Needs | [01](01-decomposition.md), [03](03-properties.md) |

## Definitions

**Prover.** A prover is a procedure that takes a statement and an environment and tries to give
a proof. It can be a list of automatic methods, a language model with tools, or a person. The
same prover can give different results in two runs. A prover is the whole system: for a language
model it is the model, the harness, its tools and the proof checker service.

**Budget.** A budget is a limit on what a prover can spend on one statement, in a stated unit:
tokens, time, or runs of the checker.

**State of a statement, for one prover and one budget.** *Proved*: the prover gave a proof inside
the budget and the checker accepted it. *Refuted*: the prover proved the negation. *Open*:
neither. "Open" says nothing about the statement alone.

**Cost of a statement.** The cost of a statement for a prover is what the prover spends, on
average over its runs, until the statement is proved. It is without limit when the prover never
proves it.

**Probability of success.** For a prover, a statement, an environment and a budget: the
probability that one run of the prover proves the statement inside the budget. Two runs of one
prover can give different results, so this is a number between 0 and 1 for each statement. Each
measure of this folder that follows is stated with this probability.

**Measured probability.** The share of successes in n independent runs with the same budget,
with its interval. One run says almost nothing about the probability.

**Reach.** The reach of a prover, in an environment T, for a probability p and a budget b, is the
set of statements that the prover proves in T with probability at least p inside the budget b.
The reach depends on the environment: a statement can be outside the reach in T and inside it in
an extension of T that has the right definitions and lemmas.

The probability in this definition has an earlier name. Sonoda, Akiyama and Uezato (2026, arXiv
2602.10538) call the probability that an agent prover reaches a verified proof inside a fixed
number of steps the "statistical provability". The reach is the set of statements for which it is
at least p. Tag: from the summary of a search result of 26 November 2026; nobody here has read
the paper (`papers/survey-O-results-2026-11-26.md`).

**Feasible decomposition.** A decomposition, or a derivation, is feasible for a prover when
each of its leaves and each of its justifications is inside the reach, in the environment that
holds its new context. In a test this means: the prover proves each part. The earlier name was
"admissible decomposition". The owner chose "feasible" on 26 November 2026, because "admissible"
has other uses: an admissible rule in proof theory, and "formally admissible" in LEAP for a
decomposition that the checker accepts.

**Decomposition number.** The decomposition number of a statement, for a prover and an
environment, is the smallest number of leaves of a feasible derivation of it. It is 1 when the
statement itself is inside the reach.

The proposal does not use this number. The owner, 26 November 2026: "it is risky to state
something we cant measure". The smallest number cannot be computed: a procedure finds one
decomposition, and its number of parts is an upper limit only. The definition stays here as an
idea for a later stage.

**Stopping rule.** A stopping rule says where the process "to decompose" of file 01 ends. The rule
of this thesis: stop at a statement when it is inside the reach of the prover, in the context that
is built, and give it to the prover. Decompose a statement that is outside the reach. The owner,
26 November 2026: "there is a stopping rule for the decomposition, because we think agentic work
can be used to solve anything below it."

A stopping rule in use can make two errors, because the reach is not known before a run:

- it stops too early: the statement is outside the reach, and the prover fails;
- it stops too late: the statement was inside the reach, and the decomposition has more parts
  than necessary.

**Estimate of the probability of success.** A procedure that gives a probability of success for a
statement and its context, with no full run of the prover. The stopping rule uses it before a
run: stop when the estimate is at least p.

The owner's question of 26 November 2026 asks for it: "what kind of statement is a putnam level
statement?" "Putnam level" is the owner's name for the reach of a current agent. The owner, on
the same day: "If possible, I would prefer probability measurements." So the answer to the
question is a probability for each statement, not a yes or a no from a property.

**Quality of an estimate.** Take statements whose probability was measured by repeated runs.

- The estimate is *calibrated* when, among the statements with an estimate near a value q, the
  share of successful runs is near q.
- One number for the quality: the mean, over the runs, of the square of the difference between
  the estimate and the result of the run, where a failure is 0 and a success is 1. A smaller
  number is better. Statisticians call it the Brier score (from memory).

**Effectiveness of a decomposition, first form.** For a decomposition of S with the children C1
to Cn, and for one prover:

> the cost of S, minus the sum of the costs of C1 to Cn, minus the cost to find the
> decomposition, minus the cost of its justification.

**Effectiveness of a decomposition, second form.** Fix one budget for the whole work. The
effectiveness is the probability that the prover proves S when it is given the decomposition,
minus the probability that it proves S alone. The cost to find the decomposition counts against
the budget.

**The form in use at this stage is the second.** It is a difference of two probabilities and it
needs no cost. This applies two decisions of the owner of 26 November 2026: cost is not a concern
of this stage, and measurements should be probabilities. The assistant applied them here; the
owner has not confirmed this line. The first form is for a later stage.

**Effective.** A decomposition is effective for a prover when its effectiveness is above zero.

**Best decomposition.** Among a set of decompositions of S, the one with the largest
effectiveness.

## Why it is defined this way

- **Effectiveness is defined for a decomposition, not for a proposed one.** This is the owner's
  point of 25 November 2026. Without a checked justification, the cost of what is left is not
  known, so the subtraction has no value.
- Logic cannot say that a decomposition is good. A child that restates the parent is useless,
  and a child that states the parent in a better form can be the key step. The two differ in cost
  only.
- The effectiveness is relative to a prover on purpose. For a strong prover, a decomposition of
  an easy statement has an effectiveness below zero, because the decomposition has its own cost.
- The first form has no value when the prover cannot prove the parent alone. The second form is
  what an experiment measures: the rate of success at equal cost.

## How to measure the probability, and how to estimate it before a run

**The measurement.** Run the prover n times on the statement, each run new and with the same
budget, and count the successes. How many runs are necessary (computed on 26 November 2026 from
the binomial distribution):

| Runs | Rule | A statement with probability 0.8 passes | A statement with probability 0.5 passes |
|---|---|---|---|
| 10 | at least 7 successes | 88 % of the time | 17 % of the time |
| 20 | at least 14 successes | 91 % of the time | 6 % of the time |
| 30 | at least 20 successes | 97 % of the time | 5 % of the time |

After one run that succeeds, the 95 % interval for the probability is 0.21 to 1.00. After 16
successes in 20 runs it is 0.58 to 0.92. So about 20 runs separate a probability of 0.8 from a
probability of 0.5.

**The limit of this measurement.** The owner, 26 November 2026: "we cannot run prover over each
lemma 10 times just to get the probability." So repeated runs are not the usual way to measure a
statement. They serve one purpose: to check an estimate, or a scale, on a sample.

**A sign that the success of a run is a matter of probability.** In the NEAR AI run on
PutnamBench, 33 problems failed in the first pass. The same run again solved 22 of them (the
leaderboard notes, read on 26 November 2026).

**The estimate before a run.** A measured probability costs many runs for one statement. The
stopping rule needs a number before a run. So does a rule of choice (file 12, part 3): it must
judge each child, and it cannot run the prover on each candidate. Four ways to get an estimate:

| Way | How it gives a probability | What it needs |
|---|---|---|
| The rate of a class | The measured rate of success of the statements of one class | A choice of classes |
| A short trial run | The prover runs with a small part of the budget, and the result changes the estimate | The relation between a short run and a full run |
| The statement of the prover | The model gives its own probability of success | A check of its calibration |
| A model of many provers | A difficulty for each problem and an ability for each prover, fitted to published results | The results of several provers for each problem |
| A place on a scale with the Putnam level as its unit (the owner's idea, 26 November 2026; under discussion in file 12) | The statement is compared with Putnam problems, whose results are known | A way to compare, and a check on a sample |

Each way is judged in the same manner: by its calibration on statements whose probability was
measured by repeated runs.

**What can define a class.** The range of the context (which parts of the library the statement
names); whether the context is complete; the source of the statement; for examples with a known
proof, its length and what it must invent (file 04, "what a child adds").

**What is not used: the size of the statement.** The owner, 26 November 2026: "the size of the
statement is not related to the size of the proof nor the difficulty". Two studies agree (survey
K): Blanchette and others (2015), "proof size cannot be estimated based solely on this coarse
measure of lemma statement size"; and Aspinall and Kaliszyk (2016), "there are no clear
relationships, and plenty of outliers".

**A stopping rule is not new as a kind.** Sketch-and-fill systems stop where an automatic method
closes the leaf. Lever (2026; checked by the writer) rejects a decomposition when the estimated
price of the children is above a fixed multiple of the price of the parent, and it reports that
the model "tends to over-decompose". What is ours: the rule stops at the reach of an agent, and
it uses an estimate of a probability that needs no full run.

**"Putnam level" in terms of persons** (from memory, not checked). The Putnam competition is for
undergraduate students. It has twelve problems in two sessions of three hours, which is about 30
minutes for each problem. A problem needs undergraduate mathematics only, and a solution is
usually about one page. So in these terms a statement of Putnam level has a complete and standard
context, a short proof, and one or two ideas to find.

**First signs, from the owner's pilot in Isabelle** (36 problems, plain arm; the figures are from
`docs/putnam-pass-analysis-2026-11-14.md` of the repository `nearAI_Isabelle`). The pilot has the
faults that file 12 names, so these are signs and not results.

- By the place of the problem in the competition, where A1 is set as the easiest and B6 as the
  hardest: the A problems 15 of 18, the B problems 8 of 18. The order inside a side is not
  regular: B1 gave 1 of 3 and A6 gave 2 of 3.
- By the range of the context: of the problems that import only the base library `Complex_Main`,
  18 of 20 were solved. Of the 6 that import `HOL-Computational_Algebra` or `HOL-Library`, none
  was solved. Four of those six have a statement that was disproved or is defective, so this
  split mixes the context with the quality of the statements.

In Lean the level is not uniform either: in the NEAR AI run the largest cost of one problem is
$11.18, about 65 times the mean of $0.17 (leaderboard, read on 26 November 2026).

## Link to the graph

- For a derivation (file 02), the effectiveness uses the leaves in place of the children.
- The least-cost derivation of file 03 is the best decomposition when the costs of the leaves
  are known. They are not known before a prover runs, so a method must estimate them.
- The relations of file 04 are candidates for that estimate: for example, a child that adds
  nothing to the parent costs little to find.

## Example

No effectiveness is measured in this repository yet. The planned experiment is the "oracle
ladder": the same prover on the parent alone, on the parent with the authors' children, and on
the parent with children from other sources.

## Limits

- **The sum of the costs of the children assumes separate work.** With a shared child the sum
  counts too much. With workers in parallel, time and work are different numbers (file 09).
- **A cost is an average.** An experiment needs several runs for each statement.
- **When one prover finds the decomposition and proves the children,** the result mixes two
  abilities: to propose and to prove.

## Open questions

1. The unit of cost. Survey E advises tokens.
2. Can the properties of file 03 and the relations of file 04 predict the effectiveness before a
   prover runs? Part 3 of the hypothesis (file 12) claims a part of this: a rule of choice from
   the statement and its context.
3. Is the first form necessary, or is the second form enough?
4. How to judge a method that proposes decompositions: by the effectiveness of its first
   proposal, or by the place of the best one in its list?
5. Which way to estimate is best calibrated, and which classes give a rate that holds for a new
   statement? A test needs statements outside the reach also: for example lemmas of large
   developments, with their probability measured by the same prover.
6. Is one estimate good for two languages? The same problem can be inside the reach in Lean
   and outside it in Isabelle, from the library or from the prover (file 12, "Between two
   languages").

## History

- 24 November 2026. "Gain" in the thesis sketch, first form.
- 25 November 2026. Second form added.
- 25 November 2026. Renamed to "effectiveness", the owner's word. Stated for decompositions
  only, after the decision on sufficiency.
- 26 November 2026. "Reach" added, relative to an environment; the owner accepted this on
  26 November. A prover defined as the whole system, after the owner's account of the Isabelle
  pilot. "Admissible decomposition" and "decomposition number" added as proposals of the
  assistant; the owner has not confirmed these two terms.
- 26 November 2026. "Description of the reach" and its quality added, after the owner asked for
  a new thing to measure: "what kind of statement is a putnam level statement?" The candidate
  properties and the first signs from the owner's pilot were added. The names of the two terms
  are the assistant's.
- 26 November 2026. "Stopping rule" added. The owner replaced the count "far fewer parts" of the
  core hypothesis by a stopping rule at the reach.
- 26 November 2026. The earlier name "statistical provability" added to the definition of the
  reach, after survey O. The paper is not read yet.
- 26 November 2026. The owner: the size of a statement is not related to the size of the proof
  or to the difficulty, and "I would prefer probability measurements". Changes: "probability of
  success" and "measured probability" added; "description of the reach", which gave a yes or a
  no, replaced by "estimate of the probability of success", with calibration as its quality; the
  size of the statement removed from the candidates; the number of runs computed; the second
  form of effectiveness marked as the form in use.
- 26 November 2026. The owner dropped from the proposal each measure that needs many runs for
  one statement: the probability of success of one statement, the reach with a limit p, the
  effectiveness of one decomposition and the best decomposition. Their definitions stay in this
  file as ideas. The proposal says "at the Putnam level" in place of "inside the reach".
- 26 November 2026. "Admissible decomposition" renamed to "feasible decomposition", the owner's
  choice. The decomposition number is marked as not used in the proposal: the owner holds that
  the proposal must not state what cannot be measured.
- 26 November 2026. The owner: repeated runs for each lemma are not practical. A note on the
  limit of the measurement was added, and a fifth way to estimate: a place on a scale with the
  Putnam level as its unit, which is the owner's idea and is under discussion in file 12.
