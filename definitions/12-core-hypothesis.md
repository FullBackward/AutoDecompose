# 12. The core hypothesis

| | |
|---|---|
| Status | Draft 0.4, 26 November 2026. A hypothesis, not a definition. The owner gave part 1 as a stopping rule and confirmed part 3, both on 26 November 2026. The owner withdrew the product rule of part 2 on the same day; what takes its place is under discussion |
| Part of the thesis | The claim that the experiments test |
| Needs | [01](01-decomposition.md), [02](02-graph.md), [07](07-cost-and-effectiveness.md) |

## The premise

A current base model in a minimal harness proves a competition problem with high probability,
when the context of the problem is complete.

- "Minimal harness": one agent loop with tools and no orchestration.
- "The context is complete": each concept that the problem names is defined in the environment,
  with its basic lemmas.

### The premise as a specification of the prover (the owner, 29 November 2026)

The owner's idea, in the owner's words: the older methods of choice by rules "are not used in
newer work because the ability of the LLM based provers contains uncertainties, but with my
hypothesis which set a bottom line for the ability of the prover, we can model the provers so
that we can use old but measurable/formalisable old approaches to get a better certainty."

In proof planning (Bundy, 1988), a method is a specification of a tactic: its preconditions and
its effects. A plan can be built before a tactic runs, because each method says what its tactic
can do. A language-model agent has no such specification. The premise gives it one:

| Proof planning | This thesis |
|---|---|
| A tactic | The fixed prover |
| The method of the tactic, with its precondition | The premise: the prover proves a statement at the Putnam level whose context is complete |
| The test of a precondition | The measure of difficulty (part 2) |
| A plan built from methods | A decomposition chosen by rules (part 3) |
| A critic, which repairs a step that failed | A part that fails returns to the search |

Two limits, which the owner accepted on the same day:

- The reason why newer work does not use these methods is the owner's explanation. No source
  states it. The proposal states only the logical point: a method needs a specification, and an
  agent has none.
- The premise holds with high probability, and the test of the precondition can be wrong. The
  specification is one "that can be tested". It is not a certainty.

## The hypothesis

For a prover of this strength:

1. **The stopping rule.** The decomposition of a statement has parts of two kinds: context to
   build, and statements to prove. It stops at each statement that is inside the reach of the
   prover when its context is built. The prover does the work below that point.
2. (Withdrawn by the owner, 26 November 2026. It was the product rule: "the probability that the
   prover proves the statement, given a decomposition, is the product of the probabilities of its
   parts." The section "The measure of a decomposition, under discussion" has the reasons and the
   owner's idea for its place.)
3. A rule that reads the statement and its context chooses a feasible decomposition more often
   than the prover alone does. A rule that is found from examples in one formal language holds in
   a second formal language.

Part 1 is a rule. It is not a claim that can fail. The claim inside it is the premise, for more
than competition problems: the prover proves a statement whose estimated probability of success
is high (file 07), also when the statement is a part of a large theorem. This reading is the
assistant's.

If part 1 holds, the decomposition number (file 07) measures how hard a statement is for a
prover, in each formal language with a proof checker. The decomposition number is the number of
statements to prove when the rule stops as early as it can. It has no comparison. If part 3 holds
also, a theory can replace a part of the guesses that a prover makes when it decomposes.

The owner removed the decomposition number from the proposal on 26 November 2026: "it is risky to
state something we cant measure". The smallest number of parts cannot be computed. A rule for the
whole proposal follows from this: each claim is stated for a sample of statements, with one run
of the prover for each statement, and no claim needs a number for one statement alone.

## The measure of a decomposition, under discussion

**Why the product rule was withdrawn.** The owner, 26 November 2026: "the lemmas are sometimes not
independent, the decomposition may have produce depending lemmas, and the probability cannot be
measured independently for each lemma, it is a diaster to calculate such probability becasue we
cannot run prover over each lemma 10 times just to get the probability." The owner asks for "a
stronger way, a simpler way, or a more clever measurement".

**The owner's idea for its place.** "I currently thinking is by summarise a measument that map the
question to the average difficulty of Putnam questions and score with comparison to putnam level".

**The assistant's reading of the idea. The owner has not confirmed it.**

- A scale of difficulty for one prover, with the Putnam level as its unit. Each statement whose
  context is built gets a place on the scale by comparison with Putnam problems.
- The score of a decomposition comes from the places of its parts. One candidate was the place
  of its hardest part. The owner then replaced a score by a test with new attempts: see "The
  procedure of choice".
- A fact that needs no independent parts: the whole is never more probable than its hardest part.
- The place of a statement is found with no repeated runs of the prover on that statement.
  Repeated runs serve one purpose only: to check the scale on a sample.

**What exists already** (files of this repository, and three searches of 26 November 2026 of
which only the summaries were read).

- Goedel-Code-Prover (2026; survey F, section 4.6, read in the paper) has a "decomposition
  score": the reduction from the parent to the hardest child, times a check that the children
  give the parent. The difficulty of a goal is a count of its operators.
- A difficulty for each problem from the results of many models exists for miniF2F (Zhang and
  others, 2025; survey O). One search found none for PutnamBench.
- In educational measurement, a model that compares two questions gives a better difficulty than
  a model that rates one question alone (arXiv 2605.18562; from a search summary).

## The procedure of choice (the owner, 26 November 2026)

**Why a procedure and not a score.** The owner: "we decompose until lemma as hard as Putnam bench,
then the score of choosing which lemma is actually impossible to calculate, becasue we havent run
the full set we cannot tell if it is a successful decomposition or not." The owner's model is a
person: "they dont really have the perfect idea that the decomposition is correct, they often by
reading and thinking of the context, select the most promising one, and if it does not work, they
try another one."

**The steps, in the owner's words.**

1. Have "a measurement of how difficult a lemma is compared to a putnam lemma".
2. "use certain algorithm based on the abstraction we have made, to select several candidate of
   decomposition with their arguments". This is the matching problem of file 06: find the rules
   of decomposition that match, and choose the parts that the match does not fix.
3. "apply the decomposition, and check if each sublemma is as hard as putnam problems, if it
   fails, we try another one."
4. "If we eventually cannot find one, we either use an agent to try with our tried history as
   prompt, then check what the agent suggest."
5. "If the agent eventually cannot find one, we can conclude on the context is not complete."

**How to compare with Putnam problems.** The owner: "we can try symbolic methods and facts
comparison methods, we should use LLMs as last resort here." And, on the meaning of this:
"symbolic analysis is what I mean, actualy any ways of comparison without the use of LLM." So the
first methods are all the ways to compare that use no language model; the comparison of the
definitions and lemmas that two statements name is one of them.

**Additions of the assistant. The owner accepted the four on 26 November 2026.**

- Two checks before the check of step 3, both by a program. The proof checker checks the
  justification with the children taken as given; file 01 requires this. A search for a
  counterexample tests each child, because a child can be false (file 03).
- The check of step 3 is a filter. A candidate that passes can fail when the prover runs. Then
  the failed part goes into the history, and the procedure tries the next candidate. The run is
  the last judge, so no score is necessary.
- "The context is not complete" is one of four causes when nothing is found. The others: the
  rules do not cover the case; the check of step 3 rejected a good candidate; the statement is
  false. The comparison of facts can give direct evidence for the first cause: a child names a
  concept for which the library has no basic lemmas.
- The measure of the whole procedure: the number of candidates that it tries before it finds an
  admissible decomposition, against the same number for the prover alone. This is the test of
  part 3.

**Earlier work to consult** (surveys J and F of this repository, read in the papers, if no other
tag is given).

- Proof planning (Bundy, 1988): "A method is a frame containing information about the
  preconditions and effects of a tactic", with a "pattern which must match". Step 2 has this
  form.
- Proof critics (Ireland and Bundy): "proof patches ... associated with different patterns of
  precondition failure". Step 4 has this purpose: to use the way in which an attempt failed. A
  warning from the same line: one critic, lemma speculation, met "few proofs for which this
  critic was applicable and successful" when it was built again in IsaPlanner.
- A counterexample filter before proof effort: the conjecture disprover of CLAM (1996), and
  quickcheck in IsaCoSy.
- The choice of a method from features, learned from a corpus: PaMpeR (108 yes-or-no features of
  the goal) and TacticToe (constants, types and subterms, with nearest neighbours). PaMpeR
  recommends special methods well and general methods poorly.
- The comparison of facts: the relevance filter of Meng and Paulson (a match by shared symbols;
  first page read) and MaSh (nearest neighbours on features; from memory).
- The use of a similar solved problem: Sultan, Stern and Shahaf (2025; abstract only) report 8 to
  28 points more with retrieval of a similar problem, on school geometry.
- From this repository (file 06): the form of the statement alone gave the recorded move as
  first guess for 41 of 192 entries, and in the first three guesses for 74. So more than one
  candidate is necessary, and the form alone is a weak signal.

**The purpose, in the owner's words (26 November 2026).** "We want to eliminate the agent
uncertainty in problem decomposition by a theory." Later on the same day the owner changed
"eliminate" to "reduce": a procedure with new attempts reduces the number of failed attempts, and
it does not remove them.

Two terms that part 3 needs. Both are proposals of the assistant; the owner has not confirmed
them.

- **Rule of choice.** A procedure that takes a statement and its context, and gives a proposed
  decomposition or an order on a set of proposed decompositions.
- **Uncertainty of a proposer.** The probability that a decomposition that the proposer gives
  fails. It fails in three ways: it is not a decomposition, because the children do not prove the
  parent or a child is false; it is not feasible, because a part is outside the reach; or it
  has more parts than necessary.

## Between two languages

The owner, 26 November 2026: that a rule holds between languages "can be researched with the
definition of the langauge, and the context range avaliable in the language".

A decomposition that moves from a language A to a language B can change from three sources. The
first two are the owner's. The third is an addition of the assistant.

| Source | What it changes | Where it is in this folder | How to find it |
|---|---|---|---|
| The definition of the language: its logic | What a statement can say, and what a justification is | Files 00 and 05 | By study of the two logics |
| The range of the context in the language: its library | Which definitions and basic lemmas are built. A decomposition in B has more context to build when the library of B holds less | Files 00, 01 and 02 | By a count, for each theorem |
| The prover in that language | The reach. One model with other tools and other training data has another reach | File 07 | By measurement |

**The languages of the thesis (the owner, 26 November 2026).**

- "Formal language" means the language of a proof assistant, with its proof checker and its
  library. Verifiers of programs are outside.
- The theory and its examples are for more than two languages. The experiments are in Lean and in
  Isabelle. A rule is found in Lean and then applied unchanged in Isabelle. Rocq is a further
  test if time permits.
- The owner also wants to consider HOL Light. Survey P (`papers/survey-P-results-2026-11-26.md`)
  found: no Putnam problems and no agent with a result in HOL Light, so it is a poor language
  for the experiments; programs translate its library into Isabelle/HOL and into Rocq lemma by
  lemma, so it gives pairs with the same decomposition by construction. The owner then gave it
  a part ("yes, add it"): HOL Light is a language of the theory and of its examples. No prover
  in HOL Light is planned.
- Two pairs keep the kind of logic and change the library: Lean with Rocq, and Isabelle/HOL with
  HOL Light (from memory). Such a pair separates the second source of the table from the first.

The claim across languages in an exact form (the assistant's wording, not confirmed): when the
context to build and the reach are taken into account, the rule chooses the same decomposition in
A and in B, up to the abstraction of file 05. The differences that are left come from the logic,
and the thesis must list them.

## What would refute it

- Statements of large developments with a high estimated probability lie outside the reach
  much more often than competition problems do. Then the stopping rule stops too early on real
  theorems, and the premise does not carry over from competition problems.
- (Withdrawn with the product rule, 26 November 2026: "The whole succeeds much less often than
  the product of its parts.")
- The rule chooses a feasible decomposition no more often than the prover alone. Then the
  statement and its context do not hold enough for the choice, or the prover uses it already.
- A rule that is found in one language does no better than no rule in a second language. Then the
  rule is a fit to one language. It is not a theory.

## What is not claimed

- Not the cost. The owner, 26 November 2026: "I dont really care about the cost ... the cost is
  what later optimisation might concern but not this stage. And the point is to make the
  decompositon measuable."
- Not that the rule finds the best decomposition, and not that it finds one for each statement.
  Part 3 claims a higher rate than the prover alone.
- Not the third case of context (file 01): a statement whose concepts nobody has invented.
- Not a number for one statement alone. The owner dropped five items from the proposal on
  26 November 2026, because each needs many runs of the prover for one statement: the probability
  of success of one statement; the reach as a set with a limit p; the place of one statement on a
  scale; the effectiveness of one decomposition; the best decomposition. The proposal uses "at
  the Putnam level" in place of "inside the reach". Each claim is for a sample of statements.

## Evidence so far

| Evidence | What it supports | Limit |
|---|---|---|
| NEAR AI on PutnamBench in Lean: 639 of 672 in one pass with an open-weight model and one tool; all 672 after retries | The premise, for Lean | Reported by its authors; the hardest problem took more than three days |
| The owner's pilot in Isabelle: a plain agent solved at least 23 of 36 drawn problems | That the premise is possible in Isabelle | A limit of two hours, one attempt for each problem, a tool server in development, defective statements |
| miniCTX and RLMEval (survey K): the rate of success rises when the context is given | That the reach depends on the context | Other provers and other problems |
| Tarjan's algorithm in Why3, Coq and Isabelle (Chen and others; survey L): 49 lemmas in Why3 and 46 in Isabelle, and "the proof relies on the same arguments in the three formal systems" | Part 3: a decomposition by persons can stay the same between languages | One theorem. Persons moved the invariants by hand |
| FormaTheoria against the Rocq proof of the Odd Order theorem (survey L): the Lean side has fewer declarations in five sections and eighty times as many in one section. The authors ascribe this to "the decomposition found by RefineAgent" | That the decomposition by an agent varies much | Reported by the authors. Two developments are compared afterwards; it is not an experiment |
| The demo of 25 November 2026: the form of the statement gave the recorded move as first guess for 41 of 192 entries, and no signal gave 22 | That a simple signal from the statement is weak | The labels of the library are not validated. The test did not use the reach |

No experiment has tested part 1, part 2 or part 3 yet. Survey L found no experiment that gives
the lemmas of one assistant to a prover in another assistant and compares the result.

## Why it is stated this way

- **A stopping rule, and no count.** An earlier draft of part 1 said that the decomposition has
  "far fewer parts than the lemmas of current formal developments". The owner, 26 November 2026:
  "we have nothing to compare to, and the compare is not very meaningful". The lemmas of a formal
  development were cut for persons and for other tools, so their number is not a sound
  reference. The count was withdrawn. The decomposition number stays as a measure.
- **An example of the stopping rule, from the owner's pilot.** For a Putnam problem the plain
  agent stops at once: the problem is inside its reach. The forced arm went on and cut the same
  problem into many small parts for a hammer. That is the error "it stops too late" of file 07.
- **Each measure is a probability.** The owner, 26 November 2026: "If possible, I would prefer
  probability measurements." The reach is a probability of success with a limit p. The stopping
  rule compares an estimate of that probability with p. (The product rule of part 2 was
  withdrawn on 26 November 2026.) The effectiveness is a difference of two probabilities. No measure uses the size of a
  statement or of a proof.
- **Part 3 can be tested in two stages.** First: an estimate of the probability (file 07) tells
  whether a statement is inside the reach, with no run of the prover. The owner's question for
  this stage: "what kind of statement is a putnam level statement?" Second: a rule of choice that
  uses this estimate chooses decompositions.
- **A budget is necessary inside the reach.** Without one, repeated attempts make each probability
  above zero enough.
- **The principle is not new; the level is.** "Decompose until a fixed prover closes each leaf"
  is the base of sketch-and-fill systems, with a hammer as the prover. The claim here is about a
  prover at the level of an agent, and about the grain that such a prover permits.
- **The nearest earlier statement of the same idea.** Barkeshli, Douglas and Freedman (2026,
  Section 4.4; checked by the writer): "Different reasoning agents will find different sets of
  abstractions useful." In their words an abstraction is a lemma or a definition that is made
  into one vertex. They ask "How will they know a good abstraction?" and they list possible
  answers. They give no measure. The reach is our answer for one prover.
- **Part 3 has two sentences on purpose.** The second sentence separates a theory from a fitted
  model. The systems that estimate the difficulty of a subgoal work in one language each: Lever in
  Lean, and Quarry in Rocq (Quarry from its abstract only).

## Open questions

1. (The question on "far fewer" was withdrawn with the count, 26 November 2026.) How often does
   the stopping rule stop too early, and how often too late, when it uses an estimate of the
   probability in place of repeated runs?
2. (The question on the scope of the product rule was withdrawn with the rule, 26 November
   2026.) What measures a decomposition in its place? How does a statement get its place on a
   scale with the Putnam level as its unit: by one run, by the comparison of a model, or by
   another way? Does the scale hold for lemmas of large developments?
3. How to count context to build in the decomposition number: as leaves, or as a second number?
4. The form of the rule of choice: a list of schemas with conditions (file 05), an order on
   proposals, or a function that is fitted to data?
5. Where do the failed decompositions come from? Successful examples alone show nothing to
   avoid. One source: other proposals for the same statement, run with the same prover.
6. Which differences between Lean, Isabelle and Rocq come from the logic, and which from the
   library or the prover?

## History

- 24 November 2026. Another agent's sentence: a decomposition wins above some size of goal.
- 26 November 2026. The owner: a base model in a minimal harness solves a Putnam-level problem, so
  decomposition becomes the question of how to split into such problems for subagents.
- 26 November 2026. The owner: given a prover, there is a decomposition into subproblems that the
  prover solves with probability p; cost is for a later stage; the aim is to measure.
- 26 November 2026. The owner: what is new is the level of the prover, a subagent.
- 26 November 2026. The owner: the context must be taken into account. Draft 0.1.
- 26 November 2026. The owner stated the purpose (to remove the uncertainty of the agent by a
  theory) and confirmed part 3. The owner: the transfer between languages "can be researched with
  the definition of the langauge, and the context range avaliable in the language". Added: part 3,
  two terms, "Between two languages", two refuters, three rows of evidence, three open questions.
  The line "not how to find the decomposition" was removed, because part 3 is about the choice.
  Draft 0.2.
- 26 November 2026. The owner said that "far fewer parts" was not clear. Part 1 got a plainer
  last sentence and an example; its meaning did not change, and the owner has not yet confirmed
  it. The owner added a thing to measure: "what kind of statement is a putnam level statement?"
  It is in file 07 as "description of the reach", and it is the first stage of a test of part 3.
- 26 November 2026. The owner withdrew the count: "we can just say that there is a stopping rule
  for the decomposition, because we think agentic work can be used to solve anything below it."
  Part 1 is now the stopping rule. The first refuter and open question 1 were changed to agree.
  Draft 0.3.
- 26 November 2026. The owner prefers probability measurements, and holds that the size of a
  statement says nothing of the difficulty. "Description of the reach" became "estimate of the
  probability of success" in this file and in file 07.
- 26 November 2026. The owner withdrew the product rule of part 2: lemmas are not always
  independent, and a probability for each lemma by repeated runs costs too much. The owner's
  idea for its place: a measurement against the difficulty of Putnam problems. Part 2, its
  refuter and open question 2 were changed, and the section "The measure of a decomposition,
  under discussion" was added. Draft 0.4.
- 26 November 2026. The owner: no score can say before the runs whether a decomposition
  succeeds. The choice is a procedure: candidates by a match with the abstraction and the
  context, a check of each child against the Putnam level, a new attempt after a failure, then
  an agent with the history, then the report that the context is not complete. The comparison
  with Putnam problems uses symbolic methods and the comparison of facts first, and a language
  model last. The section "The procedure of choice" was added.
- 26 November 2026. The owner accepted the four additions to the procedure, changed "eliminate"
  to "reduce" in the purpose, and made the order of methods exact: each way of comparison
  without a language model comes first.
- 26 November 2026. The owner chose the languages: the theory and its examples for more than two
  languages, the experiments in Lean and in Isabelle, a rule from Lean to Isabelle, and "formal
  language" as the language of a proof assistant. The owner asked to consider HOL Light; survey P
  gives the facts. "The languages of the thesis" was added to "Between two languages".
- 26 November 2026. The owner added HOL Light as a language of the theory and of its examples,
  with no prover planned for it.
- 26 November 2026. "Admissible" became "feasible", the owner's choice. The owner removed the
  decomposition number from the proposal, because it cannot be measured.
- 26 November 2026. The owner dropped five more items from the proposal for the same reason
  ("What is not claimed", last point), and confirmed the two preconditions of the study of
  scaling. A new wording of the three parts is in `local/proposal-drafts.md`, Section 3; this
  file takes it when the owner confirms it.
- 29 November 2026. The owner: the premise sets "a bottom line for the ability of the prover",
  so the prover can be modelled and the older, formal methods of choice by rules can be used
  again. The section "The premise as a specification of the prover" was added, with the two
  limits that the owner accepted. The wording of the three parts is now that of the owner's
  proposal draft (`local/proposal-draft.tex`), not that of `local/proposal-drafts.md`.
