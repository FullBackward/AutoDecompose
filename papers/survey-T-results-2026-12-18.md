# Survey T: how programs are verified today, and what a harness can take in

18 December 2026.

## 1. The question and the method

**The question.** On 18 December 2026 the owner said two things. The first is a position on the
second decision: "I actually think that these two can actually be combined", with program
verification as "the more important one" and with the words "you can use the putnam as a
baseline". The second is a request: "I might also need information on how actually the formal
verification process nowadays is being done." The owner knows that Why3 exists and that
AutoCorrode exists, and said: "I don't know which formal language is used", and "this harness
needs to be generalized enough to include all." The survey asks four things.

1. In which ways are programs verified today?
2. For each way, what does a person write, what does the tool make of it, in which formal
   language, and who proves the result?
3. Which of these ways reach a proof assistant today?
4. What can "include all" mean for the harness?

**The method.** This is a small survey. It has four sources.

- Six web searches on 18 December 2026. The writer read the summaries of the results only.
- Three readers, which are agents that fetch a page and report quotations. They opened the site
  and the manual of Why3 (version 1.9.0), the pages of Frama-C WP, Boogie, Dafny and Viper, the
  abstract of one paper on a new intermediate language, five papers on the verification of Rust,
  one interview study, the pages of seL4, and one abstract.
- Surveys Q, R and S of this repository.
- Two counts by a script in the files of PutnamBench and of NTP4VC.

**Tags.**

- **[P]** a reader opened the source on 18 December 2026 and reported the words or the numbers.
- **[S]** from the summary of a search result. The source was not opened.
- **[Q]**, **[S-R]** and **[S-S]** from survey Q, survey R and survey S.
- **[A]** counted by a script of the writer.
- **[M]** from the memory of the writer. Not checked.

**Limits.** Two sources on practice in industry could not be opened: the article of Amazon Web
Services in the Communications of the ACM, and the paper "Formal Methods in Industry". So the
survey says nothing on what Amazon uses. The map of section 3 is the writer's arrangement. Each
[M] item needs a read before a document cites it.

## 2. The answer in short

- **Programs are verified today in three ways.** In the first a tool turns an annotated program
  into conditions, and automatic provers answer. In the second the program lives inside one
  proof assistant, and persons prove statements about it there. In the third a tool checks the
  program and gives no statement to prove.
- **The first way is the most used.** In an interview study of 30 practitioners, 26 use
  automatic deductive verification and 15 use interactive proving [P].
- **The first way has three intermediate languages, Why3, Boogie and Viper.** Each front end
  for a programming language translates into one of them [P].
- **Why3 is the only one of the three that names proof assistants as back ends.** They are
  Rocq, Isabelle/HOL and PVS. Lean is not named [P]. So Why3 is the right first entry for the
  harness, and it is not the whole of verification.
- **Why3 does not read C.** Frama-C reads C with annotations in the language ACSL, and sends
  its conditions to provers through Why3 [P]. The language of Why3 is WhyML.
- **AutoCorrode belongs to the second way.** Its program is written inside Isabelle, and no
  tool translates real Rust into it [S-R].
- **"Include all" needs a border.** The harness works on statements. It can take in each tool
  chain whose last step is "prove these statements", which is the whole first way. The second
  way has its statements inside one proof assistant already. The third way has no statements.
- **In practice the bottleneck is not only the proof.** The interview study names the writing
  of the specification, the cost, the expertise, and the upkeep of proofs [P].

## 3. Three ways to verify a program

### 3.1 Conditions for automatic provers

A person writes the program with a specification and with loop invariants. A tool derives the
verification conditions. A solver answers each one. The tools share a design with two layers: a
front end for each programming language, and an intermediate verification language below it.

| Intermediate language | What a person writes | Automatic provers | Proof assistants that its page names | Tag |
|---|---|---|---|---|
| Why3, language WhyML | WhyML, or C with ACSL (Frama-C WP), Ada (SPARK 2014), Rust (Creusot), OCaml (Cameleer) | 17 are named, among them Alt-Ergo, cvc5, Z3, E and Vampire | Rocq, Isabelle/HOL and PVS. Lean is not named | [P] |
| Boogie | Boogie, or Dafny, C (VCC, HAVOC), Spec#, Move | Z3. "Support for CVC5 and Yices2 is experimental" | None | [P] |
| Viper | Viper, or Rust (Prusti), Python (Nagini), Go (Gobra) | Z3, directly or through Boogie | None | [P] |
| None: the tool writes for the solver itself | Rust with ghost code (Verus) | An SMT solver, through SMT-LIB | None | [P] |

- **Why3 on itself [P].** "Why3 is a platform for deductive program verification." It "provides
  a rich language for specification and programming, called WhyML, and relies on external
  theorem provers, both automated and interactive, to discharge verification conditions."
  "WhyML is also used as an intermediate language for the verification of Rust, OCaml, or Ada
  programs."
- **The logic of WhyML [P].** It has "an ML-style type system with polymorphic types, variants
  (sum types), and records", algebraic data types and inductive predicates, and functions as
  values. Why3 translates a condition down for each prover. For example one transformation
  replaces algebraic data types by first-order definitions.
- **Frama-C WP on itself [P].** "It is based on weakest-precondition calculus and relies on
  external automated provers and proof assistants to finalize the assessment of the desired
  properties." It "allows proving that ACSL contracts are fulfilled for all possible executions
  of the code." It names Alt-Ergo, Coq, Z3 and CVC4, "And all other provers supported by the
  Why3 platform."
- **Boogie on itself [P].** "Boogie is a modeling language, intended as a layer on which to
  build program verifiers for other languages." Its tool "generates verification conditions
  that are passed to an SMT solver."
- **Viper on itself [P].** It "comprises a novel intermediate verification language, also named
  Viper, and automatic verifiers for the language". Its logic "is a variant of implicit dynamic
  frames, which can be used to encode a variety of reasoning paradigms, including separation
  logics."
- **The three are one kind [P].** A paper of 2026 on a new intermediate language, B3, says:
  "Successful IVL tools such as Boogie, Why3, and Viper generate Verification Conditions (VCs)
  that are sent to an SMT solver."

**What happens when the solver fails.** The person adds an annotation or a lemma and tries
again [M]. With Why3 the person can also prove the condition in a proof assistant. The manual of
Why3 gives two phases: "Edition of a proof script for the goal, typically inside a proof editor
provided by the external interactive theorem prover", and "Replay of an existing proof script."
In a Coq file from Why3, "The user is supposed to fill the script after the statement." [P]

### 3.2 The program inside a proof assistant

The program, or a model of it, is a term of the logic of one proof assistant. The rules for
reasoning about programs are defined in that logic as well. Persons write the proofs, with the
tactics of the proof assistant. Survey R calls the two forms of this way route 3 and route 4.

| Tool or project | What goes in | The proof assistant | Tag |
|---|---|---|---|
| seL4 | The C code of a kernel, about 10,000 lines for RISC-V | Isabelle/HOL. The proof goes "from high-level specifications to binary code" | [P] |
| AutoCorrode | A program in µRust, which a person writes inside Isabelle | Isabelle/HOL, with a calculus of weakest preconditions and tactics for separation logic | [S-R] |
| Aeneas | Safe Rust, which the tool turns into pure functions | F*, Rocq, HOL4 and Lean, and ACL2 since December 2026 | [P] |
| hax | Rust with contracts | F*, Rocq and Lean | [P] |
| RefinedRust, Corten | Rust | Rocq, with the framework Iris | [P] |
| VST, CompCert, CakeML | C in Rocq; a compiler in Rocq; a compiler in HOL4 | Rocq and HOL4 | [M] |

- **What this way gives.** A paper of 2026 calls it foundational. Of the tools of section 3.1
  it says: "they all rely on external solvers, which limits the expressiveness of
  specifications, precludes foundational end-to-end guarantees" [P].
- **What it costs.** The pages of seL4 say that the proofs "are updated continuously, whenever
  a pull request is merged", and that there were "no functional correctness defects in verified
  code since the functional correctness proof completed in 2009" [P].
- **Models on this way.** One report of 2026 takes Rust through Aeneas into Lean and uses two
  provers with a language model. It says: "The Lean kernel re-checks every proof, constituting
  the trust boundary", and "We did not observe AI provers bypassing the inherent difficulty of
  finding the right invariant" [P].

### 3.3 Checks that give no statement

- **Model checking with a bound.** Kani takes Rust to the input of the model checker CBMC [P].
  The answer is that no error exists up to the bound.
- **Other analyses.** Solvers for Horn clauses, and abstract interpretation [P for two Rust
  tools]. For designs of systems, the language TLA+ with its model checker [S].
- **Why they are here.** They are a large part of practice. In the effort to verify the Rust
  standard library, which Amazon convened, "6 out of 9 of the completed challenges use Kani"
  [P]. They give no statement that a proof assistant can prove.

### 3.4 One language on all three ways

Rust shows the three ways side by side. The table is from one paper of September 2026 [P].

| Tool | What the program becomes | What answers |
|---|---|---|
| Creusot | Why3 | SMT solvers |
| Prusti | Viper | SMT solvers |
| Verus | SMT-LIB | An SMT solver |
| Kani | The input of CBMC | SAT and SMT solvers, with a bound |
| Aeneas | Pure functions | A person, in a proof assistant |
| RefinedRust | A model in Rocq | Rocq, with automation |

The same effort for the Rust standard library gives its first lesson as "No one-size-fits-all
approach." [P]

## 4. How the work is done in practice

One interview study of 2026 asked 30 practitioners from 17 institutions [P].

- **The tools.** 26 use automatic deductive verification, and 15 use interactive proving. The
  study names Rocq, Isabelle and Lean as proof assistants, and Dafny, F*, Verus and Viper as
  automatic verifiers.
- **The specification.** "Transcribing the user intent is […] the bottleneck." The study
  reports that the specification is sometimes the bottleneck, "as opposed to the well-known
  issue of completing proofs".
- **The effort.** "19 out of 29 participants said that working on verification requires a lot
  of expertise".
- **The upkeep.** "Proof maintenance is an open issue that a lot of interviewees addressed
  (12/29)."
- **The solvers.** "Automation is both a blessing and a curse". "Automated verification tools
  are often seen as black boxes (9/29)". 16 of 29 name the performance, and 4 name non-linear
  arithmetic.
- **The wishes.** A counterexample when a proof fails (10 of 29), and more automation.
- **Language models.** "LLM and AI technologies were looked forward to as a possible avenue
  for specification and proof generation" (8 of 29).

On benchmarks, one workshop paper of 2026 reports that agents "achieve near-saturation
performance on the correct portions" of two Lean benchmarks of verified code, and that they
"consistently identify errors in specifications and implementations within the benchmarks
themselves" [P]. This agrees with surveys R and S.

## 5. What this means for the harness

This section is the reading of the writer. The owner has decided nothing here.

### 5.1 What "include all" can mean

The harness works on statements. So the three ways are three cases.

1. **The first way is inside.** Each of its tool chains ends with conditions. The chosen level
   of the record, a statement in a simply typed logic over a vocabulary, is the level of these
   conditions. One front end for each intermediate language brings its conditions to the
   record.
2. **The second way is at the border.** Its statements exist in one proof assistant, together
   with the program and with the rules for programs. To ask "would another proof assistant be
   better" the harness must move all three. This is the full conversion that the owner judged
   to be too much work. Survey R treats the simple case, a program of pure functions.
3. **The third way is outside.** It gives no statement.

So a claim that the harness can keep is this: it takes in each tool chain whose last step is
"prove these statements".

### 5.2 Why Why3 comes first, and what comes after it

- Why3 is the one intermediate language that already names proof assistants as back ends [P].
  The data of NTP4VC comes through it [Q].
- Why3 does not cover Dafny, Verus, Prusti or the tools on Boogie and Viper.
- **A proposal of the writer for the general case.** The tools of the first way all write for
  an SMT solver at their last step. The language of that step, SMT-LIB, is a typed first-order
  language. A second front end, from SMT-LIB to the record, would bring in each of them. The
  price is a statement that was shaped for a solver and not for a reader. This is from the
  writer's reasoning and was not checked in any source.

### 5.3 Where the harness sits in the practice of today

A person who uses Why3 or Frama-C sends each condition to the solvers first. The harness has
its place after that step, for the conditions that the solvers do not prove. Today a person
proves them by hand in one proof assistant that the person knows. The harness adds a prover
with a language model, and the choice of the proof assistant. The paper of NTP4VC must be read
for one fact: whether its 600 conditions are those that the solvers of Why3 do not prove.

### 5.4 What "all verification is correct" needs

The owner named this as "the main point". A verified program rests on five links.

1. The specification says what the person wants. No tool checks this.
2. The tool derives conditions whose truth gives the specification. This rests on the tool.
3. Each condition in the proof assistant means what the condition of the tool means. This
   rests on the conversion.
4. The proof assistant accepts a proof of each condition.
5. The proof uses no axiom beyond those that are allowed.

Link 4 is the strong one. Survey S found a failure of link 3 and a failure of link 5 in the
Rocq side of NTP4VC. So the harness earns the word "correct" by checks on links 3 and 5, and it
must say that links 1 and 2 are outside it.

### 5.5 The owner's position on the two routes, and two facts for it

**The position (18 December).** Both routes are in. Route 2, program verification, is the main
one. Route 1, PutnamBench, is the baseline. The owner called this "debatable".

**The writer's reason for it.** The claim of the harness is that the suitable proof assistant
depends on the kind of problem. One kind of problem cannot show this. A second kind is needed,
and PutnamBench is the cheapest second kind. It also shows how strong the prover is in each
proof assistant on a known kind, apart from verification.

**Two facts.**

- A top agent in Lean proves nearly all of both sets: 669 of 672 problems of PutnamBench and
  597 of 600 conditions of NTP4VC [S-R]. So "solved" holds for both in Lean. What is open in
  verification is the specification, real code at scale, and Isabelle and Rocq, where no source
  runs such an agent.
- By the count of problems, route 2 is the larger set: 600 conditions against 410 problems in
  all three proof assistants. By the count of sources it is the smaller: 202 programs [S-S].
  For a baseline of proofs only, 206 of the 410 problems ask for no answer, and 25 of these
  have a Rocq file that needs the standard library only. On route 2, 263 of the 600 Rocq
  conditions are untouched by the defect of survey S [A].

## 6. Sources, and what was not read

**Pages that a reader opened [P].** The site of Why3 (https://www.why3.org/) and its manual,
version 1.9.0; Frama-C WP (https://www.frama-c.com/fc-plugins/wp.html); the README of Boogie
(https://github.com/boogie-org/boogie); Dafny (https://dafny.org/); Viper
(https://www.pm.inf.ethz.ch/research/viper.html); the pages of seL4
(https://sel4.systems/Verification/).

**Papers that a reader opened [P].**

- Brugger, Denis, Müller, "Toward Practical Deductive Verification: Insights from a Qualitative
  Survey in Industry and Academia", arXiv:2510.20514, version 2 of 23 January 2026.
- Farka, Abate, Linker, Ertel, "Corten - Foundational Verification of Rust Programs",
  arXiv:2609.04372, 3 September 2026. The table of section 3.4 is its Table 2.
- Le Blanc, Lam, "Lessons Learned So Far From a Community Effort to Verify the Rust Standard
  Library", arXiv:2510.01072, version 3 of 26 October 2025.
- Le Blanc, Lam, "Surveying the Rust Verification Landscape", arXiv:2410.01981, 2 October 2024.
- Klaus, Conejero, Tolmach, "A Rust-to-Lean Verification Pipeline with AI Provers: An
  Experience Report", arXiv:2605.30106, version 2 of 2 July 2026.
- Gladshtein, Leino, "Formalization of a Realistic Verification-Condition Generator for an
  Intermediate Verification Language", ITP 2026. Abstract only.
- McCarthy, "Verifying RustCrypto's Fixsliced AES-128 in ACL2", arXiv:2612.05755, 3 December
  2026. Abstract only.
- Sosso, Arora, Spitters, "Agentic Proving for Program Verification", a workshop of ICLR 2026.
  Abstract only.

**Not read.**

- "Systems Correctness Practices at Amazon Web Services", Communications of the ACM, 2025. The
  site refused the reader.
- ter Beek and others, "Formal Methods in Industry", 2024. The site refused the reader.
- The pages of seL4 that a reader opened do not name the tools that bring its C code into
  Isabelle.
- Each [M] item, and the proposal of section 5.2.
