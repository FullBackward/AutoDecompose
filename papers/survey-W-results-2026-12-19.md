# Survey W: a guarantee for the conversion from a specification to a statement of a proof assistant

19 December 2026.

## 1. The question and the method

**The question.** The harness turns the specification of the user into statements for a proof
assistant. The owner decided on 19 December 2026 that a program must check this conversion,
that the user can read each statement and stop the work, and that the result must not depend
on that reading. The owner's words: "We have to maybe find a way to prove that the machine
check is sufficient to say the equilibrium, because we are constructing the abstraction
directly above these proof assistants. If we are not able to guarantee the translation from
the specification to the statement of the proof assistant is correct, the whole work can be
meaningless." The writer reads the dictated word "equilibrium" as "equivalence". The survey
asks three things.

1. What does the earlier work prove, or check by a machine, for a conversion of this kind?
2. What does a check of the vocabulary guarantee, and what does it not guarantee?
3. Which claim must the thesis prove, so that a check by a program is sufficient?

**The method.** Six web searches on 19 December 2026, of which the writer read the summaries
only. Four readers, each an agent that fetches a page and reports quotations. One paper that a
fifth reader fetched as a PDF, and that the writer then read as text. One file of the standard
library of Why3, read by the writer. One Rocq file, written by the writer and compiled on the
owner's machine.

**Tags.** **[P]** a reader opened the source and reported the words. **[R]** the writer read
the text of the source. **[S]** from the summary of a search result. **[X]** run on the
owner's machine. **[S-S]** and **[S-V]** from surveys S and V. **[M]** from the memory of the
writer, not checked. **[W]** the reasoning of the writer.

## 2. The answer in short

1. The earlier work states the requirement in the form that the owner asks for. A chain of
   tools is correct when there is "a definition of validity and a proof that validity is
   preserved in each component" [R] (Cohen and Johnson-Freyd, 2024, Section 1).
2. There are two ways to get that proof. The first proves the converter correct once. The
   second makes the converter give a certificate for each run, and a proof assistant checks
   the certificate. The work on real tools takes the second way, because "Proving front-end
   soundness once and for all for a realistic verifier implementation is practically
   infeasible" [P] (Parthasarathy and others, 2024, Section 1).
3. A realization check is not sufficient alone. A realization check shows that the constants
   of the proof assistant obey the shared theory of a concept. Section 5 holds a statement
   that Rocq proves for its own division, and that is false for a second pair of functions
   that obeys the same theory of Why3 [X].
4. Two more conditions make the check sufficient, and a program can check both. The theory
   must fix the concept wherever its guard holds. The statement must use the concept only
   where its guard holds. Section 5 holds this as a theorem that Rocq accepts [X].
5. The checks that use a model or sampled numbers are not a guarantee. Two papers of 2026 say
   so in their own words (Section 4.6).
6. Three things stay trusted after the claim of Section 6. They are the tool that derives the
   conditions from the program, the kernel of the proof assistant with its axioms, and one
   proof on paper for each proof assistant.
7. The authors of Why3 treat the problem in the tool. They write the mapping to Rocq and to
   Isabelle, and they prove each axiom of a theory in the proof assistant. Their rule for the
   division of C is right. NTP4VC has rules of its own, and one of them is wrong (Section
   4.7). So the first answer for the harness is to use the mapping of the tool and to write
   none.

## 3. The chain and its links

| Link | From, to | Who does it | A guarantee that exists |
|---|---|---|---|
| A | The wish of the user, to the specification | The user | None by a program. The user approves the root (decision of 19 December) |
| B | The program with its specification, to the conditions | The verification tool, for example Frama-C with Why3 | Certificates for each run exist for Boogie and for a part of Viper (Section 4.2). The writer found none for Why3 or Frama-C |
| C | A condition, to the record of the abstraction | The harness | None yet. The record is a statement of a simply typed logic over named concepts (decision of 13 December) |
| D1 | The record, to the statement of the proof assistant: the connectives, the quantifiers, the types | The harness | None yet. Section 6 |
| D2 | The record, to the statement of the proof assistant: each named concept, to a constant of the library | The harness | The realization of Why3 (Section 4.3), which Section 5 shows to be not sufficient alone |
| E | The statement, to "proved" | The kernel of the proof assistant | The kernel, with the list of the axioms that a proof uses |

The owner's requirement is on the links C, D1 and D2. Link B stands before them, and a fault in
link B is not found by any check on the later links.

## 4. What the earlier work proves or checks

### 4.1 A formal meaning for the logic of the tool

Cohen and Johnson-Freyd give a formal meaning to the logic of Why3 in Coq [R].

- The reason. The trusted code of a chain of tools "can easily exceed hundreds of thousands of
  lines", and "even if all parts are individually correct, differences in assumptions or
  semantics between layers can still produce unsoundness" [R] (Section 1). A footnote gives
  approximately 20,000 lines for the trusted base of VST, and approximately 500,000 lines for
  Frama-C with Why3 and CVC4 [R] (Section 1, footnote 1).
- The meaning. An interpretation gives a value to each symbol that the theory leaves open.
  "A formula is valid" when "every full interpretation satisfies it" [R] (Section 6).
- A step of the tool is sound "if, whenever all of the output tasks are valid, so is the input
  task" [R] (Section 6). The paper proves two steps of Why3 sound, and it proves a proof
  system sound [R] (Sections 7.1 and 7.3).
- The meaning uses three axioms of Coq: the excluded middle, indefinite description, and
  functional extensionality [R] (Section 2).
- Limits. No function types and no lambda terms, and a subset of the data types [R]
  (Section 7.4). A thesis of 2025 by the first author adds an implementation of Why3 in Coq
  that can be run [S].

Reading [W]. This paper gives the reference meaning that the record needs when the conditions
come from Why3: a condition is valid when it holds for each interpretation that obeys the
theory. The writer found no equal work for Lean or for Isabelle.

### 4.2 A certificate for each run

Parthasarathy, Dardinier, Bonneau, Müller and Summers validate the translation from Viper to
Boogie [P].

- "For each run of the verifier, we automatically generate a proof in Isabelle" [P]
  (abstract). The proof shows that the correctness of the Boogie program implies the
  correctness of the Viper program.
- The evaluation has 72 files. "the times to check the proofs range from 38 seconds to 4
  minutes" [P] (Section 5).
- What stays needed: "Two fundamental requirements of our approach are the existence of a
  formal semantics for the input language and IVL" [P] (Section 7). The subset has no loops
  [P] (Section 2.1).
- The earlier paper of 2021 by three of the authors "validates the verification condition
  (VC) generation implementation of Boogie programs" [P] (Section 6).

Reading [W]. Link B has a guarantee for two tools, by certificates that Isabelle checks. The
method is the model for the links C and D: the harness gives a certificate with each
statement, and the proof assistant checks it.

### 4.3 The realization of a theory

The manual of Why3, version 1.9.0, defines a realization [P] (Section 10.2).

- A realization provides "definitions for some of its uninterpreted symbols and proofs for
  some of its axioms" [P].
- Its use: "one can show the consistency of an axiomatized theory and/or make a connection to
  an existing library (of the proof assistant) to ease some proofs" [P].
- It exists for Coq, for Isabelle/HOL and for PVS [P] (Sections 10.3 to 10.5).
- "Why3 does not track dependencies between realizations and theories" [P] (Section 10.2).
- Not found by the reader: a sentence that a rule which maps a symbol of Why3 to a built-in
  symbol of a prover must be justified by a realization [P] (Sections 12.3 to 12.5, of which
  a part was read).

Cohen and Johnson-Freyd describe the effect: to realize a theory is to "give a model for the
theory axioms and definitions", and "future Coq proofs of Why3 goals can use the instantiated
datatypes and definitions directly" [R] (Section 2).

Reading [W]. A realization shows that one model of the theory exists, and it connects the
theory to the library. It does not show that a statement which is proved with the constants of
the library is valid in the sense of Section 4.1. Section 5 has an example.

### 4.4 The general form of a translation between logics

The theory of institutions has the standard form of the claim [S]. A translation from one
logic to another has a map of sentences and a map of models. It must obey the satisfaction
condition: a model of the target satisfies a translated sentence exactly when its reduced model
satisfies the original sentence [S]. Proofs of the target can be used for the source when each
model of the source has an expansion to the target [S]. One source says that the translations
in the tool Hets cannot be verified automatically [S]. The works are those of Goguen and
Burstall and of Cerioli and Meseguer [M].

Reading [W]. The claim of Section 6 is a claim of this form.

### 4.5 A translation of proofs with mapped types

The tool hol2dk translates the proofs of HOL Light to Rocq [P]. "Various HOL-Light types and
functions have been mapped to the corresponding types and functions of the Rocq standard
library" [P] (README, "Examples"). It translated the Multivariate library, "more than 20,000
theorems" [P]. The README does not say what a person must prove for a mapping [P]. The paper
(Blanqui, LPAR 2024) was not read.

Reading [W]. Here the proofs are translated with the statements, and Rocq checks them again.
A wrong mapping makes a proof fail. The harness has no proof to translate at the root, so this
safety does not carry over.

### 4.6 Checks by a model or by sampled numbers

Two papers of 2026 check a formal statement against a text in natural language.

- Mei and Douglas, for Lean, use a judge that is a model, a numerical check and a check for
  empty statements [P]. "No single check establishes faithfulness, and we treat verification
  as a stack" [P] (Section 3). The numerical check "should only be used as a partial check for
  correctness" [P] (Section 3.2). The three checks together accept 5 wrong statements of 105,
  3 of 154 and 14 of 153 on three sets, and they flag 45.1 %, 38.4 % and 14.7 % of the correct
  statements [P] (Table 2).
- Amrollahi, Lopez and Barrett formalize a text, translate it back, formalize it again, and
  ask Z3 whether the two formal statements are equivalent [P]. "We therefore treat formal
  consistency as necessary but not sufficient" [P] (Section 3).
- In ITPEval, a check that proves two statements equivalent confirms 54.0 % of the accepted
  translations of statements [S-V].

Reading [W]. These works start from natural language, where no proof is possible. The
conversion of the harness starts from a formal condition and ends at a formal statement. So a
proof is possible, and the harness does not need an estimate.

### 4.7 How Why3 itself treats division

This section was added on 19 December 2026, after the owner asked how people treat the
problem. The writer read the files of the Why3 repository, from the mirror
`github.com/AdaCore/why3`, branch `master` [R].

- **Two named theories.** The standard library has `int.EuclideanDivision` and
  `int.ComputerDivision`. The second is the division of C. Each theory has its own `div` and
  `mod` [R] (`stdlib/int.mlw`).
- **A division in a program has a guard.** In each theory the division of a program is
  declared with `requires { y <> 0 }` and `ensures { result = div x y }` [R] (`stdlib/int.mlw`,
  lines 176 to 182 and 286 to 292). So a program that divides gives a condition that the
  divisor is not 0.
- **The mapping to Rocq is a rule that the authors wrote.** The file `drivers/coq-common.gen`
  maps the `div` of `int.ComputerDivision` to `ZArith.BinInt.Z.quot`, and the `mod` to
  `ZArith.BinInt.Z.rem`. Its comment says that Coq provides these "with the same convention as
  mainstream programming language such C, Java, OCaml" [R].
- **Each axiom is proved in Rocq.** The file `lib/coq/int/ComputerDivision.v` holds each axiom
  of the theory as a lemma about `Z.quot` and `Z.rem`, with a proof [R]. The driver then
  removes these axioms from the output (`remove prop Div_mod`, and the others) [R].
- **The authors met the fault of Section 5.** The same driver holds a rule that is commented
  out. It mapped the `div` of `int.EuclideanDivision` to `ZArith.BinInt.Z.div`. The comment
  says "removed: Coq Zdiv is NOT true Euclidean division: Zmod can be negative, in fact
  (Zmod x y) has the same sign as y" [R]. The realization file now defines its own function:
  it is `Z.div x y` when the remainder is not negative, and `Z.div x y + 1` otherwise [R]
  (`lib/coq/int/EuclideanDivision.v`).
- **Isabelle has no constant for either division, so Why3 defines them.** The file
  `lib/isabelle/Why3_Int.thy` defines `cdiv` as `sgn a * sgn b * (|a| div |b|)`, and `cmod`,
  `ediv` and `emod` in the same way. It then proves each axiom of the two theories [R].
- **No driver for Lean.** The folder `drivers/` has drivers for a proof assistant with the
  names `coq`, `isabelle` and `pvs` only [R]. A search found an answer of November 2023 in the
  archive of the Lean community that Why3 did not support Lean [S].
- **The automatic provers.** In SMT-LIB, version 2.7, `div` and `mod` are defined "according
  to Boute's Euclidean definition" [P]. For a divisor of 0 the standard says that such terms
  are meaningful, and that "the declaration imposes no constraints on their value" [P]
  (theories `Ints` and `Reals`, notes). It names the two other definitions, rounding toward 0
  and rounding down, as "less robust" [P].
- **NTP4VC has rules of its own.** Its repository holds the rule folders `lib/Rocq4Why3`,
  `lib/Lean4Why3` and `lib/Isabelle` [X]. Its rule for Rocq maps the `div` of
  `int.ComputerDivision` to `Z.rem` and the `mod` to `Z.quot` [S-S]. The rule of Why3 for the
  same symbol is the reverse, and it is the right one [R]. The writer did not look for the
  reason why NTP4VC has rules of its own.

Reading [W]. The people who make the tool treat the problem in the tool. They name each
division, they write the mapping to each prover by hand, and for a proof assistant they prove
each axiom about the chosen constant. Where the library has no constant with the right
meaning, they define one. The fault is not a property of Rocq. Each of the three proof
assistants has more than one division, and the common sign `/` is the division of C in none of
them [S-S]. For a divisor of 0, the practice is a guard in the program and an open value in
the logic. The proof assistants give a fixed value there, and the practice accepts this
difference.

### 4.8 Generators of verification conditions for Lean

This section was added on 19 December 2026. The writer had said that Why3 ships no driver for
Lean, and the owner did not believe that nobody had written a generator of verification
conditions for Lean. The owner is right. Section 4.7 holds for Why3 only.

- **Lean has its own generator.** The tactic `mvcgen` is in Lean itself. The user writes the
  program in Lean, with variables that change and with loops, and states the specification as
  a theorem. The tactic breaks the theorem into verification conditions. It "does require an
  invariant for the loop" [P] (tutorial for Lean 4.36.0). Lean 4.35.0 has "`vcgen`, a faster
  and more general successor of `mvcgen`", which is "still marked experimental" [P] (release
  notes of 4.35.0). On one benchmark `vcgen` "needs 0.32 s where `mvcgen` needs 66 s, and the
  kernel checks the resulting proof in 0.53 s instead of 246 s" [P].
- **Run on the owner's machine.** The first example of the tutorial is in
  `local/conversion-check/mysum_mvcgen.lean`. Lean 4.36.0 accepts it with exit code 0. The
  theorem uses the three standard axioms of Lean and no `sorry` [X]. Lean reports that
  `mvcgen` is deprecated, and that `vcgen` replaces it [X].
- **Verifiers that are built in Lean.** Loom "is a framework for automated generation of
  foundational multi-modal verifiers", and it "is based on the monadic shallow embedding of an
  executable program semantics into Lean 4 theorem prover" [P] (package page). Velvet "is a
  Dafny-style verifier for imperative programs embedded in the Lean proof assistant" [P]
  (repository). Its conditions go to SMT solvers, and one example shows a "manual proof after
  SMT failure" [P]. Two papers are a paper on Loom at POPL 2026 and a paper on Velvet at CAV
  2026 [S]. Strata is a platform in Lean with a chain from Python, Java and JavaScript to
  verification conditions for SMT solvers [S].
- **Other languages into Lean.** Aeneas takes Rust into Lean, and also into Rocq, F*, HOL4 and
  ACL2. The tool hax takes Rust into Lean, Rocq and F* [S-T]. One report of 2026 says that the
  Lean side of hax "is currently under active development" [S].
- **From Why3 into Lean.** The authors of NTP4VC wrote this bridge. Their reason: "we find no
  sufficient native VCs available in Lean for a NTP4VC benchmark", and "We overcome this
  issue by translating the VCs generated from other industrial verification pipelines (Why3
  ... and Frama-C ...) into Lean" [P] (introduction). The bridge is a printer of Why3 that
  the authors changed, a Python program, and "more than 2400 mapping & rewriting rules written
  by human experts in ITP, in total for Isabelle, Lean, and Rocq" [P] (Section 3.1).
- **How NTP4VC checks its rules.** "The correctness of the rules is supported by syntax
  checking over the translation results on one hand, and cross-validation by other experts
  (our first, second, and last authors) on the other hand" [P] (Section 3.1). The paper states
  a caveat: "Implementation bugs in any of these components may potentially render some
  benchmark cases unprovable" [P] (Section 4). The reader found no proof of a rule inside a
  proof assistant. The reader read Sections 1 to 5 word for word and the rest as a summary.

**The routes that a tool ships.**

| The program is written in | Tool | Rocq | Isabelle | Lean |
|---|---|---|---|---|
| WhyML, C with ACSL, Ada | Why3, with Frama-C and SPARK | Yes | Yes | No |
| Rust | Aeneas | Yes | No | Yes |
| Rust | hax | Yes | No | Yes, in development |
| Lean | `mvcgen` or `vcgen`, Loom, Velvet | No | No | Yes |
| µRust | AutoCorrode | No | Yes | No |

Reading [W].

1. Tools for Lean exist, and Lean is active here in 2026. What does not exist is a route from
   Why3 to Lean that the authors of Why3 ship.
2. In the routes of the last three rows, the conditions are made inside the proof assistant.
   There is no translation between two tools, so the fault of Section 5 cannot occur there.
   The proof assistant also checks the step that makes the conditions, which is link B.
3. No language of the table reaches all three proof assistants by a shipped route. A program
   in C reaches Rocq and Isabelle. A program in Rust reaches Rocq and Lean.
4. To bring one program to all three, a person must write a translation outside the tools, as
   NTP4VC did. The check of NTP4VC is a check of syntax and a review by persons. It did not
   find the exchanged rule of survey S.

## 5. A checked example: what a realization check guarantees

**The file.** `local/conversion-check/sufficiency.v`, in Appendix A. Rocq 9.1.1 with its
standard library compiles it with exit code 0. For each of the eight theorems Rocq reports
"Closed under the global context", so no axiom is used [X].

**The theory.** The theory `int.ComputerDivision` of Why3 is the division of C, which rounds
toward zero. It has two functions, `div` and `mod`, and seven axioms. Each axiom has the guard
`y <> 0` or the guard `y > 0` [R] (file `stdlib/int.mlw` of Why3). So the theory says nothing
about `div x 0`. The file writes the seven axioms as a property `T d m` of a pair of functions.

| Theorem of the file | What it says |
|---|---|
| `realization` | The functions `Z.quot` and `Z.rem` of Rocq obey the seven axioms. This is the realization check |
| `second_model` | A second function, which gives 1 when the divisor is 0 and is `Z.quot` otherwise, obeys the seven axioms also |
| `native_statement_is_proved` | Rocq proves `Z.quot 1 0 = 0` by computation |
| `but_the_statement_is_not_valid` | It is false that `d 1 0 = 0` for each pair that obeys the axioms |
| `determined` | Each pair that obeys the axioms is equal to `Z.quot` and `Z.rem` wherever the divisor is not 0 |
| `sufficiency` | For a guarded statement, the statement on `Z.quot` and `Z.rem` is equivalent to the statement for each pair that obeys the axioms |
| `rounds_toward_zero_is_guarded` | A lemma of the Why3 theory is a guarded statement |
| `one_by_zero_is_not_guarded` | The statement `d 1 0 = 0` is not guarded |
| `exchanged_rule_fails` | The rule of NTP4VC for Rocq, which exchanges `div` and `mod`, fails the realization check at 7 and 2 |

A statement is guarded when its truth is the same for two pairs of functions that agree
wherever the divisor is not 0.

**What the example shows [W].**

1. Trust needs one direction: a proof in the proof assistant must give that the condition is
   valid. A realization gives the other direction only. A valid condition is true for the
   constants of the library, because they are one interpretation that obeys the theory.
2. The gap is real. `Z.quot 1 0 = 0` is proved in Rocq and is not valid. A proof assistant
   fixes what the theory leaves open, and a proof can use it.
3. Two conditions close the gap, and then both directions hold. The first is that the theory
   fixes the concept wherever the guard holds (`determined`). The second is that the statement
   is guarded.
4. Each condition is a theorem inside the proof assistant. The kernel checks it. No model
   and no reading by a person takes part.
5. The realization check does find the fault of NTP4VC that survey S reports [S-S]. Survey V
   said that it would [S-V], and this is now checked [X].

**Limits of the example.**

- It fixes the integers of Rocq. For the integers themselves, two models are not equal. They
  are isomorphic, and a statement must be moved along the isomorphism. Tools for this exist in
  Rocq and in Isabelle [M]. They were not checked.
- The file proves by hand that one statement is guarded. A program that proves it for each
  statement is not designed.
- The file is in Rocq only. The same theorems for Lean and for Isabelle were not written.

**Two worked examples (added the same day).** The file `local/conversion-check/examples.v`
uses the theorems above on one C function, `half`, which returns `x / 2`. Rocq 9.1.1 compiles
it with exit code 0, and each of its nine theorems uses no axiom [X]. Rocq has two divisions.
`Z.quot` rounds toward zero, as C does. The sign `/` rounds down, so `(-7) / 2` is -4.

| Specification | Right conversion, with `Z.quot` | Wrong conversion, with `/` |
|---|---|---|
| `result * 2 <= x`. The program does not meet it: at -7 it gives -3, and -6 is larger than -7 | The statement is false (`native1_is_false`), and the certificate is proved (`certificate1`) | Rocq proves the statement (`wrong1_is_proved`). The certificate cannot be proved, because the equivalence is false (`no_certificate_for_wrong1`) |
| `abs (result * 2) <= abs x`. The program meets it | The statement is proved (`native2_is_proved`), the certificate is proved (`certificate2`), and the two give the condition of the specification (`open2_holds`) | The statement is false (`wrong2_is_false`) |

The first row is the dangerous case: with no certificate, a wrong conversion makes a false
specification "proved". The second row is the harmless case: the agent fails on a true
specification, and work is lost.

## 6. The claim that the thesis must prove: a first form

This section is a proposal of the writer. The owner has not agreed to it.

**The objects.** A record `r` is a statement of the abstraction. It names concepts, and each
concept has a shared theory. `T` is the union of these theories. `X` is a proof assistant. The
native form of `r` in `X` is the statement with each concept replaced by a constant of the
library of `X`. The agents prove the native form, because the automation and the lemmas of `X`
are for its own constants. The open form of `r` in `X` is the statement "for each
interpretation of the concepts that obeys `T`, `r` holds", written with the logic of `X` only.
The open form names no constant of the library.

**The certificate of a statement.** For a record `r`, the harness makes `X` prove the
equivalence theorem: the native form holds exactly when the open form holds. The theorem
`sufficiency` of Section 5 is the pattern. It needs three things, and each is a theorem of
`X`.

| Check | What `X` proves | How often |
|---|---|---|
| C1, realization | The constants of `X` obey `T` | Once for each concept and each proof assistant |
| C2, determinacy | `T` fixes each concept wherever its guard holds | Once for each concept and each proof assistant |
| C3, guard | The statement uses each concept only where its guard holds | Once for each statement |

**The check of the form.** A fourth check, C4, is on the open form. A program takes the term
that `X` built from the text of the open form, with each implicit argument shown, and compares
it with the record, symbol by symbol. Each of the three proof assistants can print such a term
[M].

**The claim.** Assume that C1 to C4 hold for a record `r` in `X`. Then two things follow.

1. `X` proves the native form exactly when `X` proves the open form. This is the equivalence
   theorem, and the kernel of `X` checks it.
2. The open form is true in the standard model of `X` exactly when `r` is valid in the logic
   of the abstraction. This is a proof on paper, once for each proof assistant. It says that
   the connectives, the quantifiers and the simple types of the abstraction mean the same in
   `X`.

**What follows from the claim [W].**

- Trust. A proof of the native form in `X` gives that `r` is valid.
- One problem in three proof assistants. The native forms of one record in Lean, in Isabelle
  and in Rocq are true together or false together. So a comparison of the three is a
  comparison on one problem.
- The size of the trusted text. The only text whose meaning is not checked by a kernel is the
  open form, and it holds logic only.

**Part 2 of the claim for each proof assistant [W].** For Isabelle/HOL the logic is of the
same kind as the abstraction, a simply typed logic, so the proof is short. For Lean and for
Rocq the logic is a dependent type theory. Two known points need care. The logic of the
abstraction is classical, so Rocq needs the three axioms of Section 4.1. Each type of the
abstraction has an element, as in Why3, where "all Why3 types are inhabited" [R] (Section
7.4), and a type of Lean or of Rocq can be empty. A reference for the proof was not read.

**Which statements need the certificate [W].** Only the root and each required part. For each
other part, the proof assistant checks that the children give the parent, on the statements as
converted. A wrong conversion of such a part can make the work fail, and it cannot make a
false root proved. So the cost of the certificates grows with the number of roots and not with
the size of the graph. This reading holds for the result of one problem. Whether the
comparison of the proof assistants needs more is open (Section 7, point 5).

**What stays trusted.**

- Link A. The user approves the root.
- Link B. The tool that derives the conditions. A certificate exists for Boogie and for a part
  of Viper, and the writer found none for Why3 or Frama-C.
- The program that reads the output of the tool into the record.
- The kernel of `X`, and the axioms that a proof uses.
- The proof on paper of part 2 of the claim.

**The ways to the guarantee, and the pick of the writer.** Way 0 was added after the owner's
remark of 19 December: "I believe the validity of the translation rely on the tool we use, and
if we cannot guarantee the validity solely by the tools' design and specifications, we are
doing too much work here."

| Way | What is proved | Cost | Trusted after it |
|---|---|---|---|
| 0. The mapping that the tool ships, with its proofs (Section 4.7) | Each axiom of each theory, in the proof assistant, by the authors of the tool | None for the harness, where the tool has a driver: Rocq and Isabelle for Why3. The harness writes no rule of its own | The tool, as for each user of Why3 today. A value outside a guard stays open |
| 1. A certificate for each statement (this section) | The equivalence theorem, by the kernel, for each root | A proof for each root; C1 and C2 once for each concept | The open form, which holds logic only |
| 2. A verified converter | The program of the conversion, once | A formal meaning of each proof assistant inside a proof assistant. The work of Section 4.2 calls this "practically infeasible" for real tools | The formal meanings |
| 3. Checks with no proof | Nothing. A second converter, a read-back, or a round trip gives evidence | Small | The conversion |

The first pick of the writer was way 1, with way 3 as an aid for the user who reads. After the
owner's remark and Section 4.7, the pick of the writer is way 0 wherever the tool ships a
mapping. Where the tool ships none, as for Lean with Why3, there are two choices. The harness
can leave that proof assistant out for the problems of that tool. Or a mapping is written, and
each axiom is proved in the proof assistant, as the authors of Why3 do. That is the check C1,
once for each theory. Way 1 then stays as later work, for the value outside a guard.

## 7. Open points

1. **A program for C3.** For which statements can a program prove the guard with no help? The
   tools for programs give a separate condition for each division by zero [M]. So their
   conditions can be expected to be guarded. This is not checked.
2. **The number of concepts.** C1 and C2 are needed for each concept: the integers, the two
   divisions, lists, maps, machine integers, and more. The number that the 600 conditions of
   NTP4VC use was not counted.
3. **Concepts with no value outside a guard.** Survey R found the same pattern for an index
   outside a list: Lean gives a default, Isabelle gives an unspecified value, and Rocq needs
   an explicit default. The guard condition is the same idea, and it was not written for
   lists.
4. **A problem of mathematics that is given in one proof assistant.** It is not a record with
   a shared theory. For a concept with a complete theory, such as the real numbers, C1 and C2
   are possible [M]. For a concept of a large library that has no shared theory, they are not.
   Then no certificate exists, and the user must read the translated statement.
5. **The parts and the comparison of the proof assistants.** The hypothesis H3 of the proposal
   compares the rules of decomposition across proof assistants. It may need the certificate
   for each part and not only for the root.
6. **The reference for part 2 of the claim.** A proof that the simply typed logic is embedded
   in Lean and in Rocq with no change of truth.
7. **The rules of NTP4VC.** Answered in Section 4.8: the paper names a check of syntax and a
   review by three of the authors. Why the authors did not use the drivers of Why3 for Rocq
   and for Isabelle was not found.
8. **Which proof assistants a program can reach.** With the shipped routes only, the choice
   depends on the language of the program (Section 4.8). Whether each program must reach all
   three proof assistants is a question for the owner.

## 8. Sources

**Read by the writer [R].**

- Cohen, Johnson-Freyd, "A Formalization of Core Why3 in Coq", Proceedings of the ACM on
  Programming Languages 8 (POPL), article 60, January 2024. The copy at
  https://www.osti.gov/pages/servlets/purl/2311377 . Read: Sections 1, 2, 6, 7.2, 7.4 and
  7.5, as text from the PDF.
- The standard library of Why3, file `stdlib/int.mlw`, module `ComputerDivision`, from
  https://raw.githubusercontent.com/AdaCore/why3/master/stdlib/int.mlw on 19 December 2026.
- Five more files of the same repository, on the same day: `drivers/coq-common.gen`,
  `drivers/coq.drv`, `lib/coq/int/ComputerDivision.v`, `lib/coq/int/EuclideanDivision.v` and
  `lib/isabelle/Why3_Int.thy`. Also the list of the names in the folder `drivers/`.

**Opened by a reader [P].**

- Parthasarathy, Dardinier, Bonneau, Müller, Summers, "Towards Trustworthy Automated Program
  Verifiers: Formally Validating Translations into an Intermediate Verification Language",
  PLDI 2024, https://arxiv.org/abs/2404.03614 , version 2. A part of Section 4.5 and the start
  of Section 5 were not read word for word.
- The manual of Why3, version 1.9.0, https://www.why3.org/doc/itp.html (Section 10.2, in
  full) and https://www.why3.org/doc/technical.html (Sections 12.3 to 12.5, in part).
- Mei, Douglas, "Beyond LLM Judge: Mechanical Verification for Agentic Autoformalization",
  https://arxiv.org/abs/2610.20573 , version 2 of 21 October 2026. Sections 1 to 6.1 word for
  word.
- Amrollahi, Lopez, Barrett, "Faithful Autoformalization via Roundtrip Verification and
  Repair", https://arxiv.org/abs/2604.25031 , version 3 of 21 September 2026. Sections 1 to
  6.2 word for word. Its results were not read word for word, and they are not used here.
- The README of hol2dk, https://github.com/Deducteam/hol2dk .
- The theories `Ints` and `Reals` of SMT-LIB, version 2.7,
  https://smt-lib.org/theories-Ints.shtml and https://smt-lib.org/theories-Reals.shtml .
- The manual of Why3, version 1.9.0, the foreword and chapter 7, "Other Input Formats",
  https://www.why3.org/doc/input_formats.html .
- The tutorial "Verifying Imperative Programs Using mvcgen" for Lean 4.36.0,
  https://lean-lang.org/doc/tutorials/4.36.0/mvcgen/ , and the release notes of Lean 4.35.0,
  https://lean-lang.org/doc/reference/4.36.0/releases/v4.35.0/ . Each page was read word for
  word for its first part only.
- The package page of Loom, https://reservoir.lean-lang.org/@verse-lab/Loom , and the
  repository of Velvet, https://github.com/verse-lab/velvet .
- Xu, Luan, Wang, Leang, Wang, Li, Li, Watt, "Neural Theorem Proving for Verification
  Conditions: A Real-World Benchmark" (NTP4VC), https://arxiv.org/abs/2601.18944 , version 2
  of 28 January 2026. Sections 1 to 5 word for word, the rest as a summary.

**From search summaries only [S].** The definition of a comorphism between institutions and
the borrowing of proofs, from papers on the tool Hets. The thesis of Cohen (Princeton, 2025).
A paper of 2026, "Beyond Compilation: Human-Calibrated Evaluation of Semantic Faithfulness in
Lean Autoformalization". The paper of Blanqui, "Translating HOL-Light proofs to Coq", LPAR
2024, https://doi.org/10.29007/6k4x .

**Run on the owner's machine [X].** `local/conversion-check/sufficiency.v` and
`local/conversion-check/examples.v` with Rocq 9.1.1, the Docker image `rocq/rocq-prover:9.1`.
The outputs are `output.txt` and `output-examples.txt` in the same folder.
`local/conversion-check/mysum_mvcgen.lean` with Lean 4.36.0.

**Not checked.** The paper of 2021 on the verification conditions of Boogie. A certificate for
the conditions of Why3 or of Frama-C. The tools that move a statement along an isomorphism.

## Appendix A. The file `sufficiency.v`

```coq
(* What a realization check guarantees, and what it does not guarantee.

   The example is the theory int.ComputerDivision of the standard library of
   Why3: the division that rounds toward zero, as in C.
   Rocq 9.1, standard library only. No axiom is used. *)

From Stdlib Require Import ZArith Lia Zquot.
Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* 1. The shared theory.                                               *)
(* The seven axioms of int.ComputerDivision, as a property of a pair   *)
(* of functions (d, m). Each axiom has the guard "y <> 0" or "y > 0".  *)
(* ------------------------------------------------------------------ *)

Definition T (d m : Z -> Z -> Z) : Prop :=
  (forall x y, y <> 0 -> x = y * d x y + m x y) /\
  (forall x y, x >= 0 /\ y > 0 -> 0 <= d x y <= x) /\
  (forall x y, y <> 0 -> - Z.abs y < m x y < Z.abs y) /\
  (forall x y, x >= 0 /\ y > 0 -> d x y >= 0) /\
  (forall x y, x <= 0 /\ y > 0 -> d x y <= 0) /\
  (forall x y, x >= 0 /\ y <> 0 -> m x y >= 0) /\
  (forall x y, x <= 0 /\ y <> 0 -> m x y <= 0).

(* ------------------------------------------------------------------ *)
(* 2. The realization check: the constants of Rocq obey the theory.    *)
(* ------------------------------------------------------------------ *)

Lemma quot_rem_facts x y : y <> 0 ->
  x = y * Z.quot x y + Z.rem x y /\
  (0 <= x -> 0 <= Z.rem x y < Z.abs y) /\
  (x <= 0 -> - Z.abs y < Z.rem x y <= 0).
Proof.
  intro Hy. split.
  { apply Z.quot_rem'. }
  split; intro Hx.
  - apply Zrem_lt_pos; assumption.
  - apply Zrem_lt_neg; assumption.
Qed.

Theorem realization : T Z.quot Z.rem.
Proof.
  unfold T.
  split; [|split; [|split; [|split; [|split; [|split]]]]]; intros x y H.
  - apply (quot_rem_facts x y H).
  - destruct H as [Hx Hy]. assert (Hy0 : y <> 0) by lia.
    destruct (quot_rem_facts x y Hy0) as (E & P & _).
    assert (Hx0 : 0 <= x) by lia. specialize (P Hx0). nia.
  - destruct (quot_rem_facts x y H) as (_ & P & N).
    destruct (Z_le_gt_dec 0 x) as [Hx|Hx].
    + specialize (P Hx). lia.
    + assert (Hx0 : x <= 0) by lia. specialize (N Hx0). lia.
  - destruct H as [Hx Hy]. assert (Hy0 : y <> 0) by lia.
    destruct (quot_rem_facts x y Hy0) as (E & P & _).
    assert (Hx0 : 0 <= x) by lia. specialize (P Hx0). nia.
  - destruct H as [Hx Hy]. assert (Hy0 : y <> 0) by lia.
    destruct (quot_rem_facts x y Hy0) as (E & _ & N).
    specialize (N Hx). nia.
  - destruct H as [Hx Hy].
    destruct (quot_rem_facts x y Hy) as (_ & P & _).
    assert (Hx0 : 0 <= x) by lia. specialize (P Hx0). lia.
  - destruct H as [Hx Hy].
    destruct (quot_rem_facts x y Hy) as (_ & _ & N).
    specialize (N Hx). lia.
Qed.

(* ------------------------------------------------------------------ *)
(* 3. The realization check alone is not sufficient.                   *)
(* A second pair of functions obeys the same theory. A statement that  *)
(* Rocq proves for its own constants is false for the second pair.     *)
(* ------------------------------------------------------------------ *)

Definition d2 (x y : Z) : Z := if y =? 0 then 1 else Z.quot x y.

Lemma d2_away_from_zero x y : y <> 0 -> d2 x y = Z.quot x y.
Proof.
  intro Hy. unfold d2. destruct (Z.eqb_spec y 0); [contradiction|reflexivity].
Qed.

Theorem second_model : T d2 Z.rem.
Proof.
  destruct realization as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  unfold T.
  split; [|split; [|split; [|split; [|split; [|split]]]]]; intros x y H.
  - rewrite d2_away_from_zero by assumption. apply A1; assumption.
  - rewrite d2_away_from_zero by lia. apply A2; assumption.
  - apply A3; assumption.
  - rewrite d2_away_from_zero by lia. apply A4; assumption.
  - rewrite d2_away_from_zero by lia. apply A5; assumption.
  - apply A6; assumption.
  - apply A7; assumption.
Qed.

(* The statement "1 divided by 0 is 0". It uses a division outside its guard. *)
Definition one_by_zero (d m : Z -> Z -> Z) : Prop := d 1 0 = 0.

Theorem native_statement_is_proved : one_by_zero Z.quot Z.rem.
Proof. reflexivity. Qed.

Theorem but_the_statement_is_not_valid :
  ~ (forall d m, T d m -> one_by_zero d m).
Proof.
  intro H. specialize (H d2 Z.rem second_model).
  unfold one_by_zero, d2 in H. simpl in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* 4. What makes the check sufficient.                                 *)
(* (a) The theory fixes the two functions wherever the guard holds.    *)
(* (b) The statement uses the functions only where the guard holds.    *)
(* Then the statement on the constants of Rocq is equivalent to the    *)
(* statement for every pair of functions that obeys the theory.        *)
(* ------------------------------------------------------------------ *)

Theorem determined d m : T d m ->
  forall x y, y <> 0 -> d x y = Z.quot x y /\ m x y = Z.rem x y.
Proof.
  intros (Hdm & _ & Hmb & _ & _ & Hmp & Hmn) x y Hy.
  assert (Hq : d x y = Z.quot x y).
  { apply Zquot_unique_full with (r := m x y).
    - unfold Remainder. specialize (Hmb x y Hy).
      destruct (Z_le_gt_dec 0 x) as [Hx|Hx].
      + left. assert (G : x >= 0 /\ y <> 0) by lia. specialize (Hmp x y G). lia.
      + right. assert (G : x <= 0 /\ y <> 0) by lia. specialize (Hmn x y G). lia.
    - apply Hdm; assumption. }
  split; [exact Hq|].
  pose proof (Hdm x y Hy) as E1. pose proof (Z.quot_rem' x y) as E2.
  rewrite Hq in E1. lia.
Qed.

Definition agree (d1 m1 d' m' : Z -> Z -> Z) : Prop :=
  forall x y, y <> 0 -> d1 x y = d' x y /\ m1 x y = m' x y.

Definition guarded (s : (Z -> Z -> Z) -> (Z -> Z -> Z) -> Prop) : Prop :=
  forall d1 m1 d' m', agree d1 m1 d' m' -> (s d1 m1 <-> s d' m').

Theorem sufficiency (s : (Z -> Z -> Z) -> (Z -> Z -> Z) -> Prop) :
  guarded s ->
  (s Z.quot Z.rem <-> forall d m, T d m -> s d m).
Proof.
  intro G. split.
  - intros H d m HT.
    assert (A : agree d m Z.quot Z.rem).
    { intros x y Hy. apply (determined d m HT x y Hy). }
    apply (proj2 (G d m Z.quot Z.rem A)). exact H.
  - intro H. apply H. exact realization.
Qed.

(* A guarded statement: the lemma Rounds_toward_zero of the Why3 theory. *)
Definition rounds_toward_zero (d m : Z -> Z -> Z) : Prop :=
  forall x y, y <> 0 -> Z.abs (d x y * y) <= Z.abs x.

Theorem rounds_toward_zero_is_guarded : guarded rounds_toward_zero.
Proof.
  intros d1 m1 d' m' A. unfold rounds_toward_zero.
  split; intros H x y Hy; specialize (H x y Hy); destruct (A x y Hy) as [E _].
  - rewrite <- E. exact H.
  - rewrite E. exact H.
Qed.

(* The statement of part 3 is not guarded, so the theorem does not apply to it. *)
Theorem one_by_zero_is_not_guarded : ~ guarded one_by_zero.
Proof.
  intro G.
  assert (A : agree Z.quot Z.rem d2 Z.rem).
  { intros x y Hy. split; [|reflexivity]. symmetry. apply d2_away_from_zero. exact Hy. }
  pose proof (proj1 (G Z.quot Z.rem d2 Z.rem A) native_statement_is_proved) as H.
  unfold one_by_zero, d2 in H. simpl in H. discriminate H.
Qed.

(* ------------------------------------------------------------------ *)
(* 5. The rule of NTP4VC for Rocq, with "div" and "mod" exchanged,     *)
(* fails the realization check.                                        *)
(* ------------------------------------------------------------------ *)

Theorem exchanged_rule_fails : ~ T Z.rem Z.quot.
Proof.
  intros (H & _).
  assert (G : 2 <> 0) by lia. specialize (H 7 2 G).
  vm_compute in H. discriminate H.
Qed.

Print Assumptions realization.
Print Assumptions second_model.
Print Assumptions but_the_statement_is_not_valid.
Print Assumptions determined.
Print Assumptions sufficiency.
Print Assumptions rounds_toward_zero_is_guarded.
Print Assumptions one_by_zero_is_not_guarded.
Print Assumptions exchanged_rule_fails.
```

The output of `rocq compile sufficiency.v`:

```
The Rocq Prover, version 9.1.1
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
Closed under the global context
exit_code=0
```
