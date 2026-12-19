# Survey V: one result from parts that different proof assistants proved

18 December 2026.

## 1. The question and the method

**The question.** The assistant asked the owner where the choice of the proof assistant sits
in the harness: one proof assistant for the whole problem (option 1), or one for each part
(option 2). With option 2 no single proof assistant checks the whole. The whole is correct
only if a statement means the same in each proof assistant. The owner answered on 18 December
2026: "Option 2 is novel, but the weak point is tricky as you stated, I wonder is there present
work to solve that gap." The survey asks three things.

1. Which earlier work joins parts that different proof assistants proved?
2. What does each kind of work check by a machine, and what does it trust?
3. What does this give the harness?

**The method.** Survey L of this repository, for the work before 2026. Five web searches on 18
December 2026, of which the writer read the summaries only. One reader, which is an agent that
fetches a page and reports quotations. It opened six sources. A seventh source was the wrong
paper, because the writer gave a wrong identifier.

**Tags.** **[P]** a reader opened the source and reported the words. **[S]** from the summary
of a search result. **[L]**, **[S-R]**, **[S-S]** and **[S-T]** from surveys L, R, S and T.
**[M]** from the memory of the writer, not checked. **[W]** the reasoning of the writer.

## 2. The answer in short

- **The gap is known, and four kinds of work address it.** No work that this survey found
  closes it for Lean, Isabelle and Rocq together.
- **Kind 1: translate each proof into one system, which checks the whole.** A paper of 2015
  states the owner's option 2 in one sentence: "A theorem can therefore be split into smaller
  blocks to be proved separately using different systems" [P]. Its example joins a proof from
  Coq with numbers from HOL.
- **Kind 2: prove by a machine that two statements are the same.** In January 2026 one group
  gave 1,276 statements in Lean "along with proofs that the Lean translation is isomorphic to
  the original Rocq" [P]. This exists for Rocq and Lean.
- **Kind 3: check the shared vocabulary once.** Each proof assistant proves that its own
  constants obey the axioms of the shared theory. Why3 has this, under the name of a
  realization [S-T].
- **Kind 4: keep a signed record of who proved what.** It makes the trust visible. It checks no
  meaning [P, S].
- **The gap is large when nothing checks it.** In one benchmark an exact test confirms 54.0 %
  of the translated statements that the target proof assistant accepts [P].

## 3. Four kinds of work

### 3.1 One system that checks every proof

- **The work [P].** Assaf and Cauderlier (2015), "Mixing HOL and Coq in Dedukti". "We use
  Dedukti as a logical framework for interoperability." Two tools translate proofs of HOL and
  of Coq into Dedukti, and Dedukti checks them.
- **The example [P].** The authors "proved in Coq the correctness of the insertion sort
  algorithm on polymorphic lists and we instantiated it with the canonical order of natural
  numbers defined in HOL." One file "takes care of matching the interfaces of the proofs coming
  from Coq with the proofs coming from HOL."
- **The cost [P].** "Most of the work went into proving that HOL's comparison is indeed a total
  order in Coq." The reader reports that this proof has several hundred lines. The join
  "required a lot of work which should be automated."
- **What it trusts [P].** "Assuming the representation is correct, a proof is valid if and only
  if its corresponding proof term is well-typed." The two translators, the checker, and three
  files that persons wrote are trusted.
- **Where the two logics do not fit [P].** "A naïve reunion of the two theories would therefore
  be inconsistent." And "since Coq is an intuitionistic system, there is no bijection between
  booleans and propositions."
- **The same line later.** Thiré exported a library of about 300 lemmas to other systems [L].
  Tools of 2026 translate from HOL Light and from Lean into this framework, and from there into
  Rocq [S]. With a language model alone, the translation of a proof succeeds for 10.5 % of the
  cases at best in one benchmark [P].

### 3.2 A proof that two statements are the same

- **The work [P].** Gross (January 2026): "Theorem is open-sourcing a (non-idiomatic) Lean
  translation of the 1276 theorem statements in Software Foundations Volume 1 ... along with
  proofs that the Lean translation is isomorphic to the original Rocq."
- **How [P].** A tool, `rocq-lean-import`, brings a Lean statement into Rocq. The group "built
  a module type which defines the notion of 'correct LF translation' using what is roughly the
  relational lifting of isomorphism along type formers".
- **The result [P].** "Our AI system was able to both translate and prove equivalence for 97%
  (1237/1276) of the statements." With six more solutions from persons it was all of them.
- **The limit [P].** "the equivalence test is quite strict and thus tends to bias the LLM
  towards giving structurally identical translations at the cost of being less idiomatic."
- **For Isabelle [W].** This kind needs a tool that brings a statement of one proof assistant
  into another. The survey found it for Lean into Rocq. It found none between Isabelle and Lean.
- **A near form [S].** One paper of 2026 aligns the libraries of HOL Light and of Rocq after a
  translation. Its identifier was not confirmed.

### 3.3 A check of the shared vocabulary

- **The work [S-T].** In Why3 a realization of a theory gives "definitions for some of its
  uninterpreted symbols and proofs for some of its axioms", in Coq or in Isabelle.
- **What it catches [W].** The defect of survey S. A realization of the division of the
  language C must prove the axiom that links the quotient and the remainder. With the two
  operations exchanged that proof fails. NTP4VC stated such facts as axioms and did not prove
  them [S-S].
- **What it does not catch [W].** It shows that the constants obey the axioms. A proof can
  still use a fact that the axioms do not give, for example the value of a division by zero.
  So the check is enough only for a concept that the shared theory fixes completely.
- **The base for it [P].** Cohen and Johnson-Freyd (2024) "give a formal semantics in Coq for
  the logic fragment of Why3", and prove two of its transformations sound.

### 3.4 A signed record of who proved what

- **The work [P, S].** The Distributed Assertion Management Framework (Al Wardani, Chaudhuri,
  Miller, 2023). An assertion is "a unit of mathematical knowledge" "that is cryptographically
  signed by its originator". A search summary says that another proof assistant "willing to
  trust the assertion's creator can use that assertion without rechecking".
- **What it gives.** The person sees which tool vouches for which part, and chooses whom to
  trust.
- **What it does not give.** A check that a statement means the same in two systems.
- **A near form [P].** One paper of 2026 gives each step of a translation its own grade of
  trust. Its core is checked in Lean.

## 4. How large the gap is with no check

- ITPEval (2026): "statement translation peaks at 29.1% pass@1 and proof translation at
  10.5%". And "a deterministic Lean 4 BEq check establishes equivalence for 54.0%" of the
  translations of one set that the target accepts, "showing that native type-checking alone
  can substantially overestimate semantic fidelity" [P].
- In PutnamBench, persons wrote three statements for one problem that differ in meaning
  [S-S].
- In NTP4VC, one rule exchanged two operations in one of three targets [S-S].

## 5. Reading for the harness

This section is the reading of the writer. The owner has decided nothing here.

1. **Option 2 is not new as an idea.** The paper of 2015 states it. What no source has is
   option 2 for Lean, Isabelle and Rocq, with provers that use a language model, and with a
   decomposition.
2. **Kind 1 gives the strongest result and costs the most.** The join of one simple fact took
   several hundred lines by hand.
3. **Kinds 2 and 3 fit the harness.** They work on statements and on the vocabulary, which is
   what the record holds. Each check is small, and a proof assistant makes it.
4. **A rule that makes option 2 safe [W].** A part can go to a second proof assistant only when
   each concept that its statement names has a checked alignment in both: the shared theory
   fixes the concept completely, and each proof assistant has proved that its constant obeys
   it. A part that fails this test stays in the first proof assistant. The gap report of the
   harness then decides where a part can go.
5. **Kind 4 is the record of the result.** The result of the harness names, for each part, the
   proof assistant that checked it, and the alignments that the whole rests on.

## 6. Sources

**Opened by a reader [P].**

- Assaf, Cauderlier, "Mixing HOL and Coq in Dedukti (Extended Abstract)", arXiv:1507.08721,
  2015.
- Gross, the thread "Autotranslation of Logical Foundations from Rocq to Lean" in the Zulip
  archive of the Lean community, January 2026.
- Wu, George, Anandkumar, "ITPEval", the abstract at a workshop of ICML 2026,
  https://icml.cc/virtual/2026/82620 .
- Cohen, Johnson-Freyd, "A Formalization of Core Why3 in Coq", POPL 2024. Abstract only.
- The site of the Distributed Assertion Management Framework,
  https://distributed-assertions.github.io/ . Its paper could not be opened.
- Kirsch, "Untrusted Authors, Trusted Answers: A Calculus of Fidelity-Graded Translations",
  arXiv:2607.14137, July 2026. Abstract only.

**From search summaries only [S].** A paper of 2026 on the alignment of the libraries of HOL
Light and of Rocq, with the tools hol2dk and Lean2dk; the package `why3-coq` with the Coq
realizations of the theories of Why3; "MiniF2F in Rocq" (arXiv:2503.04763), in which persons
checked 150 translations and found three errors; Babel-formal, which survey L holds.

**Opened by mistake.** arXiv:2602.18657 is "DSLean: A Framework for Type-Correct
Interoperability Between Lean 4 and External DSLs" (Rowney, Ahuja, Avigad, Welleck). It is not
the paper on HOL Light and Rocq, and it was not read further.

**Not checked.** Whether a tool brings a statement of Isabelle into Lean, or the reverse. The
state of the translators into Dedukti in 2026.
