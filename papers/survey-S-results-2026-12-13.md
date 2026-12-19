# Survey S: option B, routes 1 and 2 on their two data sets

13 December 2026.

## 1. The question and the method

**The question.** On 13 December 2026 the owner wrote: "Similarly, can you create a artifect that
demonstrate option B? Route 1 + Route 2, show both route with examples and explain." Option B is
the second option of the second decision (step 75 of the record). With it the first version of
the universal harness takes two kinds of problem. On route 1 the problem is a statement already.
On route 2 a tool derives the statements from a program and its specification. The survey asks
four things.

1. What do the two routes look like on real items of their two data sets, PutnamBench and
   NTP4VC?
2. Where do Lean, Isabelle and Rocq differ on each route?
3. What must the harness do on each route?
4. Can the two data sets be used as they are for a first measurement?

**The method.** The survey made no web search. It has four sources.

- The public repository of PutnamBench, at commit `5fb50bbc` of 8 December 2026.
- The public repository of NTP4VC, at commit `3ff8817c` of 9 August 2026. The writer fetched the
  600 files of the benchmark for each language, and some files of the data that are not in the
  benchmark.
- Scripts of the writer that count in these files. Appendix E has the main script.
- Examples that three proof assistants ran on the owner's machine: Lean 4.36.0-rc2 with Mathlib
  (commit `e1545ebe` of 12 November 2026), Isabelle2026, and Rocq 9.1.1. For one check, Rocq
  ran in a container with the library std++ 1.12.0, which the files of NTP4VC need.
- Survey Q and survey R of this repository, for the published results.

**Tags.**

- **[R]** a proof assistant ran the text on 13 December 2026, and accepted it or rejected it.
- **[F]** the writer read the text in a file of one of the two repositories, or in a library.
- **[A]** a script of the writer counted it in the files of the two repositories.
- **[Q]** from survey Q, and **[S-R]** from survey R.
- **[M]** from the memory of the writer. Not checked.

**Limits.** The writer chose five problems of PutnamBench and one program of the data of
NTP4VC, and chose short ones. They show that a difference exists, and not how often it occurs.
Each count is a search for a text in a file. The survey does not know which version of its
data the paper of NTP4VC measured.

## 2. The answer in short

- **Both data sets are there in the three proof assistants, and each example of this survey
  runs on the owner's machine** [R].
- **Route 2 has a common record before the proof assistants. Route 1 has none.** The conditions
  of NTP4VC come from one source, the logic of Why3, by rules. The statements of PutnamBench
  were written by persons, once for each proof assistant. In each of the five examples the
  three statements differ in form. In two of them a difference can change the meaning [F].
- **About half of the problems of PutnamBench ask for an answer, and not only for a proof**
  (346 of 672 Lean files) [A]. So route 5 is inside the data of route 1.
- **The Rocq statements of PutnamBench need more than the standard library.** 374 of 412 files
  name MathComp, Coquelicot or GeoCoq [A].
- **A statement of route 2 is five to seven times as long as a statement of route 1**, at the
  median [A].
- **258 of the 600 conditions have an "if" on a proposition.** This is a part of the logic in
  Isabelle. In Lean and in Rocq it rests on classical axioms [A, R].
- **One call of automation proves the real condition of the division program** in Lean
  (`grind`) and in Isabelle (Sledgehammer, 187 ms for the main part). In Rocq the proof is six
  lines with `lia` [R].
- **The Rocq side of NTP4VC has a defect.** The rule file for Rocq gives the remainder for the
  division of the language C, and the quotient for its modulo. 44 of the 600 conditions have the
  two operations exchanged. The Rocq library of the benchmark, which 300 conditions import,
  then has a false axiom, and Rocq proves `False` from it [F, A, R]. Section 5.5 has the
  evidence.
- **For option B this gives two tasks before a measurement.** The Rocq conditions need a
  repair or a filter. And the harness needs a check of meaning on each route (section 6).

## 3. The two routes side by side

| | Route 1, a statement already | Route 2, statements from a tool |
|---|---|---|
| The source | A problem in words | A program with its specification, in WhyML or in C |
| The common record | None. Each statement is written from the words | The condition in the logic of Why3, before the proof assistants |
| Who writes the three statements | Persons, once for each proof assistant | Rules, about 800 for each language [Q] |
| The data set | PutnamBench: 672 files in Lean, 640 in Isabelle, 412 in Rocq [A] | NTP4VC: 600 conditions, each in the three [A] |
| The length of a statement, median | 226 characters in Lean, 345 in Isabelle, 254 in Rocq [A] | 1,558 in Lean, 1,854 in Isabelle, 1,277 in Rocq [A] |
| The vocabulary | Concepts of mathematics, from the library of each proof assistant | The theories of the tool: integers, machine integers, memory, maps |
| The usual proof | An idea, and lemmas of the library | A search by automation |
| Where the three differ | The types of numbers, the form of a concept, the libraries that a statement needs | The meaning of an operation, and the axioms under an "if" |

The length is the number of characters from the keyword `theorem` to the open proof, after runs
of white space are joined into one space. Appendix E has the script.

## 4. Route 1 on PutnamBench

### 4.1 Counts [A]

- **Files.** 672 in Lean, 640 in Isabelle, 412 in Rocq. 410 problems have a file in all three.
  Each Isabelle problem has a Lean file. Two Rocq files have no Lean file.
- **An answer to find.** 346 of the 672 Lean files define a value `..._solution` that the
  prover must give. So do 325 of the 640 Isabelle files and 206 of the 412 Rocq files.
- **Libraries, Lean.** Each of the 672 files has the line `import Mathlib`.
- **Libraries, Isabelle.** Each of the 640 files imports `Complex_Main`, and 299 import nothing
  more. 215 name a theory of `HOL-Analysis`, 95 of `HOL-Computational_Algebra`, 22 of
  `HOL-Number_Theory`, 21 of `HOL-Library`, 17 of `HOL-Algebra` and 15 of `HOL-Combinatorics`.
- **Libraries, Rocq.** 204 of the 412 files name MathComp, 178 name Coquelicot and 5 name
  GeoCoq. 374 files name one of the three at least, and 38 use the standard library only.

### 4.2 Five examples

Each statement below is the text of the benchmark. A script copied it. Lean, Isabelle and Rocq
accept each one [R]. The five Rocq files are among the 38 that need the standard library only.

**Example 1, `putnam_2001_a1`. No difference of meaning.**

> Consider a set $S$ and a binary operation $*$, i.e., for each $a,b\in S$, $a*b\in S$. Assume
> $(a*b)*a=b$ for all $a,b\in S$. Prove that $a*(b*a)=b$ for all $a,b\in S$.

```lean
theorem putnam_2001_a1
(S : Type*)
[Mul S]
(hS : ∀ a b : S, (a * b) * a = b)
: ∀ a b : S, a * (b * a) = b :=
sorry
```

```isabelle
theorem putnam_2001_a1:
  fixes op :: "'a => 'a => 'a"
  assumes hop : "∀a b :: 'a. op (op a b) a = b"
  shows "∀a b :: 'a. op a (op b a) = b"
  sorry
```

```coq
Require Import Ensembles RelationClasses.
Theorem putnam_2001_a1
    (A : Type)
    (op : A->A->A)
    (hop : forall (a b: A), op (op a b) a = b)
    : forall (a b: A), op a (op b a) = b.
Proof. Admitted.
```

- The three say the same. Lean takes the operation from a type class, `[Mul S]`. Isabelle and
  Rocq take it as a variable. The chosen level has no type classes, so the record has the form
  of Isabelle and of Rocq.
- The three prove it [R]. The Lean proof and the Rocq proof have four lines. In Isabelle,
  Sledgehammer finds `using hop by metis` in 3 ms.

**Example 2, `putnam_1988_b1`. A concept that the problem defines, and one author names.**

> A \emph{composite} (positive integer) is a product $ab$ with $a$ and $b$ not necessarily
> distinct integers in $\{2,3,4,\dots\}$. Show that every composite is expressible as
> $xy+xz+yz+1$, with $x,y,z$ positive integers.

```lean
theorem putnam_1988_b1
: ∀ a ≥ 2, ∀ b ≥ 2, ∃ x y z : ℤ, x > 0 ∧ y > 0 ∧ z > 0 ∧ a * b = x * y + x * z + y * z + 1 :=
sorry
```

```isabelle
theorem putnam_1988_b1:
  shows "∀ (a :: int) ≥ 2. ∀ (b :: int) ≥ 2. ∃ x y z:: int. x > 0 ∧ y > 0 ∧ z > 0 ∧  a * b = x * y + x * z + y * z + 1"
  sorry
```

```coq
Require Import ZArith Znumtheory.
Open Scope Z.
Theorem putnam_1988_b1
    : forall (n: Z), n > 3 /\ ~ prime n -> exists (a b c: Z), a > 0 /\ b > 0 /\ c > 0 /\ n = a * b + b * c + c * a + 1.    
Proof. Admitted.
```

- The words define "composite" as a product of two numbers that are 2 or more. The Lean
  statement and the Isabelle statement carry this definition. The Rocq statement names a
  concept of the library in its place: `n > 3` and not `prime n`.
- So the Rocq statement is another statement. The two agree by a theorem, which says that a
  number above 3 that is not prime is such a product.
- The three prove their statement [R]. The witnesses are `a - 1`, `b - 1` and `1`. The Rocq
  proof needs one more step, the lemma `not_prime_divide` of the library, to get the product.
  Sledgehammer found no proof of the Isabelle statement in its default time, and the proof
  gives the witnesses by hand.

**Example 3, `putnam_2001_a5`. Three statements that differ in three places.**

> Prove that there are unique positive integers $a$, $n$ such that $a^{n+1}-(a+1)^n=2001$.

```lean
theorem putnam_2001_a5
: ∃! an : ℤ × ℕ, let (a, n) := an; a > 0 ∧ n > 0 ∧ a^(n+1) - (a+1)^n = 2001 :=
sorry
```

```isabelle
theorem putnam_2001_a5:
  shows "∃! (a :: int). ∃! (n :: nat). a > 0 ∧ n > 0 ∧ a^(n+1) - (a+1)^n = 2001"
  sorry
```

```coq
Require Import Nat.
Theorem putnam_2001_a5 
    : exists! (a n: nat), a > 0 /\ n > 0 /\ a ^ (n + 1) - (a + 1) ^ n = 2001.
Proof. Admitted.
```

- **The types of the numbers.** `a` is an integer in Lean and in Isabelle, and a natural number
  in Rocq.
- **The subtraction.** In Rocq it is the subtraction of natural numbers, which stops at zero.
  Here it does no harm, because the result must be 2001.
- **The form of "unique".** Lean says that one pair `(a, n)` exists. Isabelle and Rocq say that
  one `a` exists for which one `n` exists. In general these are two statements.
- The statements are open here, as in the benchmark.

**Example 4, `putnam_2000_b2`. Two forms of "is an integer".**

> Prove that the expression \[ \frac{gcd(m,n)}{n}\binom{n}{m} \] is an integer for all pairs of
> integers $n\geq m\geq 1$.

```lean
theorem putnam_2000_b2
: (∀ m n : ℕ, m ≥ 1 → n ≥ m → n ∣ Nat.gcd m n * Nat.choose n m) :=
sorry
```

```isabelle
theorem putnam_2000_b2:
  shows "∀m n::nat. (m ≥ 1 ⟶ n ≥ m ⟶ n dvd ((gcd m n) * (n choose m)))"
  sorry
```

```coq
Require Import Nat Reals.
Open Scope R.
Theorem putnam_2000_b2 
    : forall (n m: nat), and (ge n m) (ge m 1) -> exists (c: Z), (INR (gcd m n) / INR n) * Binomial.C n m = IZR c.
Proof. Admitted.
```

- Lean and Isabelle say it with "divides", on natural numbers. Rocq says that an integer `c`
  equals a quotient of real numbers, and its binomial coefficient, `Binomial.C`, is a real
  number.
- The three name "gcd" and "binomial coefficient", and each library answers with its own
  constant.

**Example 5, `putnam_1986_a2`. An answer to find.**

> What is the units (i.e., rightmost) digit of \[ \left\lfloor
> \frac{10^{20000}}{10^{100}+3}\right\rfloor ? \]

```lean
abbrev putnam_1986_a2_solution : ℕ := sorry
-- 3
theorem putnam_1986_a2
: (Nat.floor ((10 ^ 20000 : ℝ) / (10 ^ 100 + 3)) % 10 = putnam_1986_a2_solution) :=
sorry
```

```isabelle
definition putnam_1986_a2_solution::nat where "putnam_1986_a2_solution ≡ undefined"
(* 3 *)
theorem putnam_1986_a2:
  shows "putnam_1986_a2_solution = ⌊(10^20000) / (10^100 + 3)⌋ mod 10"
  sorry
```

```coq
Require Import Nat.
Definition putnam_1986_a2_solution := 3.
Theorem putnam_1986_a2
    : (10 ^ (20000) / (10 ^ (100) + 3)) mod 10 = putnam_1986_a2_solution.
Proof. Admitted.
```

- The problem asks for a number. Lean leaves it open with `sorry`, and Isabelle with
  `undefined`. The Rocq file gives the answer, `3`.
- Lean and Isabelle divide real numbers and then take the floor. Rocq divides natural numbers.
- This is the border with route 5. The record must say how it carries a value that the prover
  must find.

### 4.3 Reading

- On route 1 the three statements of one problem are three works of formalisation. No
  conversion made them, so no rule can be wrong. A person can choose another form, and the
  choice can change the meaning or the difficulty.
- The classes of difference in five examples are the type of a number, the subtraction of
  natural numbers, a concept that is carried or named, the form of "unique", the form of "is an
  integer", an answer that is open or given, and the library that a statement needs.
- So the first task of the harness on route 1 is a check that the three statements agree. The
  record is the result of this check, and not its start.

## 5. Route 2 on NTP4VC

### 5.1 Counts [A]

- **The benchmark.** 600 conditions in each language, 300 from the gallery of Why3 and 300
  from real C code. They come from 202 source files, 103 of the gallery and 99 C functions.
- **Libraries.** Each of the 600 Lean files has the line `open Classical`. Each of the 600
  Rocq files imports std++. In each language 300 files, the half from C code, import the
  library `Qed` of the benchmark.
- **An "if" on a proposition.** 258 of the 600 conditions have one.
- **The division of the language C.** 44 conditions have it, 37 from the gallery and 7 from C
  code. They are the same 44 conditions in the three languages.

### 5.2 One program and its condition

The program is the Euclidean division of the gallery of Why3. It is in the data of NTP4VC, in
the file `data/why3/pearl/division.mlw`, and it is not one of the 600 conditions of the
benchmark [F].

```
module Division

  use int.Int
  use ref.Refint

  let division (a b: int) : int
    requires { 0 <= a && 0 < b }
    ensures  { exists r. result * b + r = a && 0 <= r < b }
  =
    let ref q = 0 in
    let ref r = a in
    while r >= b do
      invariant { q * b + r = a && 0 <= r }
      variant   { r }
      incr q;
      r -= b
    done;
    q

end
```

Why3 derives one condition for this program. The data has it in the three languages. The text
below is the text of the data [F].

```lean
theorem division'vc (a : ℤ) (b : ℤ) (fact0 : (0 : ℤ) ≤ a) (fact1 : (0 : ℤ) < b) : (0 : ℤ) * b + a = a ∧ (0 : ℤ) ≤ a ∧ (∀(r : ℤ) (q : ℤ), q * b + r = a ∧ (0 : ℤ) ≤ r → (if b ≤ r then ((0 : ℤ) ≤ r ∧ r - b < r) ∧ (q + (1 : ℤ)) * b + (r - b) = a ∧ (0 : ℤ) ≤ r - b else ∃(r1 : ℤ), q * b + r1 = a ∧ (0 : ℤ) ≤ r1 ∧ r1 < b))
  := sorry
```

```isabelle
theorem division'vc:
  fixes a :: "int"
  fixes b :: "int"
  assumes fact0: "(0 :: int) ≤ a"
  assumes fact1: "(0 :: int) < b"
  shows "(0 :: int) * b + a = a"
  and "(0 :: int) ≤ a"
  and "∀(r :: int) (q :: int). q * b + r = a ∧ (0 :: int) ≤ r ⟶ (if b ≤ r then ((0 :: int) ≤ r ∧ r - b < r) ∧ (q + (1 :: int)) * b + (r - b) = a ∧ (0 :: int) ≤ r - b else ∃(r1 :: int). q * b + r1 = a ∧ (0 :: int) ≤ r1 ∧ r1 < b)"
  sorry
```

```coq
Theorem division'vc (a : Z) (b : Z) (fact0 : 0%Z ≤ a) (fact1 : 0%Z < b) : 0%Z * b + a = a ∧ 0%Z ≤ a ∧ (∀(r : Z) (q : Z), q * b + r = a ∧ 0%Z ≤ r -> (if decide (b ≤ r) then (0%Z ≤ r ∧ r - b < r) ∧ (q + 1%Z) * b + (r - b) = a ∧ 0%Z ≤ r - b else ∃(r1 : Z), q * b + r1 = a ∧ 0%Z ≤ r1 ∧ r1 < b)).
Admitted.
```

**The parts of the condition.** The condition has no program in it. Each part is a formula
about numbers.

| Part of the Lean text | What it says |
|---|---|
| `(a : ℤ) (b : ℤ) (fact0 : (0 : ℤ) ≤ a) (fact1 : (0 : ℤ) < b)` | The precondition of the program |
| `(0 : ℤ) * b + a = a ∧ (0 : ℤ) ≤ a` | The invariant holds at the start, with `q = 0` and `r = a` |
| `∀(r : ℤ) (q : ℤ), q * b + r = a ∧ (0 : ℤ) ≤ r →` | For each state in which the invariant holds |
| `if b ≤ r then ((0 : ℤ) ≤ r ∧ r - b < r)` | The loop goes on. The variant `r` stays at 0 or above, and it becomes smaller |
| `(q + (1 : ℤ)) * b + (r - b) = a ∧ (0 : ℤ) ≤ r - b` | The loop goes on. The invariant holds again after one step |
| `else ∃(r1 : ℤ), q * b + r1 = a ∧ (0 : ℤ) ≤ r1 ∧ r1 < b` | The loop stops. The contract of the program holds |

**What differs in the three texts.**

- Lean and Rocq state one conjunction. Isabelle states three goals, with `shows` and `and`.
- The "if" on the proposition `b ≤ r` is plain in Isabelle. The Lean file opens `Classical`
  for it. The Rocq file writes `if decide (b ≤ r)`, and `decide` comes from std++.
- The files import the library of the benchmark. This condition needs nothing from it.

**The proofs [R].**

- **Lean.** `by grind` proves the whole condition. `omega` does not, because of the products
  `q * b`. `aesop` leaves one goal.
- **Isabelle.** The first two goals are `by simp` and `by (rule fact0)`. For the third goal
  Sledgehammer gives `using fact1 by (smt (verit) left_diff_distrib' mult_cancel_right1)`, in
  187 ms.
- **Rocq.** Six lines: two calls of `lia`, a case split on `decide (b ≤ r)`, and two more calls
  of `lia`. Rocq compiled the three library files of NTP4VC with no change, then the condition
  as it is, then the proof. The report of the axioms lists `classic` and
  `constructive_indefinite_description`. They come from the library, which makes each
  proposition decidable by these axioms (`Why3/Base.v`, line 31) [F].

### 5.3 A condition from real C code

This is the shortest condition of the function `memccpy` of klibc in the benchmark, in Lean [F].
It was not run here, because it needs the whole library of the benchmark.

```lean
theorem goal4 (a : Memory.addr) (a_1 : Memory.addr) (i : ℤ) (i_1 : ℤ) (t : ℤ -> ℤ) (t_1 : Memory.addr -> ℤ) : let a_2 : Memory.addr := Memory.shift a (0 : ℤ); let a_3 : Memory.addr := Memory.shift a_1 (0 : ℤ); (0 : ℤ) < i → Memory.region (Memory.addr.base a) ≤ (0 : ℤ) → Memory.region (Memory.addr.base a_1) ≤ (0 : ℤ) → -(128 : ℤ) ≤ i_1 → i_1 ≤ (127 : ℤ) → Memory.linked t → Memory.sconst t_1 → Cint.is_uint32 i → Cint.is_sint32 i_1 → Memory.valid_rw t a_2 i → Memory.valid_rw t a_3 i → Memory.separated a_2 i a_3 i → Memory.addr_le a_1 (Memory.shift a_1 i)
  := sorry
```

The vocabulary is the memory model of the tool Frama-C: `Memory.addr`, `Memory.shift`,
`Memory.region`, `Memory.linked`, `Memory.valid_rw`, `Memory.separated`, and the ranges of the
machine integers, `Cint.is_uint32` and `Cint.is_sint32`. Each proof assistant gets these
concepts from the library of the benchmark. The Rocq form of the library states the facts of
the file `Qed` as 19 axioms [A].

### 5.4 The "if" on a proposition

| | Isabelle | Lean | Rocq |
|---|---|---|---|
| The form in the data | `if b ≤ r then ... else ...` | The same text, under `open Classical` | `if decide (b ≤ r) then ... else ...` |
| What it rests on | The logic. A proposition is a truth value | A classical axiom that makes each proposition decidable | The library std++, and two classical axioms through the library of the benchmark [R] |

258 of the 600 conditions have this form [A]. So the meaning of a condition is the same in the
three, and the axioms under it are not.

### 5.5 The division of integers, and a defect of the Rocq side

**Four operations.** A division of integers can round down, round toward zero, or keep the
remainder at 0 or above (the Euclidean division). The language C rounds toward zero.

| | `-7` by `2` | `7` by `-2` | Rounds |
|---|---|---|---|
| Lean, `/` and `%` | `-4`, rest `1` | `-3`, rest `1` | Euclidean [R] |
| Lean, `Int.tdiv` and `Int.tmod` | `-3`, rest `-1` | `-3`, rest `1` | Toward zero [R] |
| Isabelle, `div` and `mod` | `-4`, rest `1` | `-4`, rest `-1` | Down [R] |
| Rocq, `/` and `mod` | `-4`, rest `1` | `-4`, rest `-1` | Down [R] |
| Rocq, `Z.quot` and `Z.rem` | `-3`, rest `-1` | not run | Toward zero [R] |
| Rocq, `ZEuclid.div` and `ZEuclid.modulo` | not run | `-3`, rest `1` | Euclidean [R] |

Isabelle has no constant for the division of C, and none for the Euclidean division with a
negative divisor. NTP4VC defines the four constants `cdiv`, `cmod`, `ediv` and `emod` in its
theory `NTP4Verif` [F].

**The rules of NTP4VC for the division of C [F].**

```
lib/Lean4Why3/BuiltIn.yaml, lines 160 and 161
  int.ComputerDivision.mod: ['Int.tmod']
  int.ComputerDivision.div: ['Int.tdiv']
lib/Isabelle/NTP4Verif/BuiltIn.yaml, lines 169 and 170
  int.ComputerDivision.mod: ['cmod', 'NTP4Verify.cmod']
  int.ComputerDivision.div: ['cdiv', 'NTP4Verify.cdiv']
lib/Rocq4Why3/BuiltIn.yaml, lines 274 and 275
  int.ComputerDivision.mod: [Z.quot]
  int.ComputerDivision.div: [Z.rem]
```

In Rocq `Z.quot` is the quotient and `Z.rem` is the remainder: `Z.quot 7 2 = 3` and `Z.rem 7 2 =
1` [R]. So the rule file for Rocq gives the remainder for the division, and the quotient for
the modulo. In the same repository a comment of the older library of Frama-C has the two the
other way: "pdiv is replaced with (ZArith.BinInt.Z.quot x x1) by the coq driver" and "pmod is
replaced with (ZArith.BinInt.Z.rem x x1) by the coq driver" (`lib/frama-c/Qed.v`, lines 140 and
143) [F].

**Two conditions of the benchmark [F].**

| Source | Lean | Isabelle | Rocq |
|---|---|---|---|
| `euler001.mlw`, line 123, `let n3 = div n 3` | `let n3 : ℤ := Int.tdiv (n - (1 : ℤ)) (3 : ℤ)` | `let n3 :: int = (n - (1 :: int)) cdiv (3 :: int)` | `let n3 : Z := Z.rem (n - 1%Z) 3%Z` |
| `gcd.mlw`, line 38, `v <- u % v`, with the variant `v` | `Int.tmod u v < v` | `u cmod v < v` | `Z.quot u v < v` |

**The reach in the benchmark [A].** 44 of the 600 Rocq conditions contain `Z.rem` or `Z.quot`.
They are the same 44 conditions that have `Int.tdiv` or `Int.tmod` in Lean, and `cdiv` or
`cmod` in Isabelle.

**The library.** The file `Qed` of the benchmark states facts about the division of C. The
three forms of one fact [F]:

```
generation/lean/Why3/Qed/Qed.lean, line 22
axiom cdiv_neutral (a : ℤ) : Int.tdiv a (1 : ℤ) = a
generation/isabelle/Why3STD/Qed_Qed.thy, line 63
axiomatization where cdiv_neutral:   "a cdiv (1 :: int) = a"
  for a :: "int"
generation/rocq/Why3/Qed/Qed.v, line 43
Axiom cdiv_neutral : forall  (a : Z), Z.rem a 1%Z = a.
```

The Lean axiom and the Isabelle axiom are true. The Rocq axiom is false: `Z.rem 1 1 = 0` [R].
The same file has `cdiv_inv`, which says `Z.rem a a = 1` for each `a` that is not 0.

**The check [R].** Rocq 9.1.1 with std++ 1.12.0 compiled the files `Why3/Base.v` and
`Why3/Qed/Qed.v` of the repository with no change. Then it accepted this proof.

```coq
Theorem the_library_proves_False : False.
Proof.
  pose proof (cdiv_neutral 1) as H.
  vm_compute in H.
  discriminate H.
Qed.
```

Its report is `Axioms: cdiv_neutral : forall a : Z, Z.rem a 1 = a`. Appendix D has the files.

**What follows.**

1. For the 44 conditions, the Rocq statement is not the statement of Lean and of Isabelle.
2. For the 300 conditions that import the library `Qed`, a proof in Rocq can use the false
   axiom. So "proved" means "true" only when the proof does not use it. The command `Print
   Assumptions` shows this.
3. The rates of Rocq in the paper of NTP4VC can depend on this, if the paper measured these
   files. The survey does not know that. The low rates of the paper do not suggest that a
   prover used the false axiom.
4. The README of NTP4VC allows a repair: "regenerating the NTP4VC benchmark using an improved
   translation pipeline as described above and evaluating on the regenerated benchmark is
   likewise considered legitimate and acceptable", and it asks that the changes are reported
   [F].
5. The writer takes one author of NTP4VC to be the owner's supervisor. So the owner can ask
   the authors.

**What the survey did not check.** It did not compile the 44 conditions. It did not look for
other rules of this kind. It read the rule files for the division of C only.

## 6. What this means for option B

This section is the reading of the writer. The owner has decided nothing here.

### 6.1 The first measurement

- **Route 1.** 410 problems of PutnamBench have a file in all three proof assistants. About
  half of them ask for an answer, so the measurement must say how a prover gives one. The Rocq
  files need MathComp and Coquelicot in most cases, so the Rocq side needs more than the
  standard library.
- **Route 2.** The 600 conditions are there in the three. Before a run in Rocq, the rule for
  the division of C needs the repair, or the 44 conditions leave the set. For the 300
  conditions with the library `Qed`, the report of the axioms of each proof must not list an
  axiom of the division.
- **The published rates** are in survey Q, section 4.3. In the paper of NTP4VC Sledgehammer
  proves 18.00 % of the conditions and CoqHammer 5.67 %, and the best prover with a language
  model has 11.46 % in Isabelle, 3.33 % in Rocq and 3.00 % in Lean [Q]. A later agent reports
  597 of 600 in Lean and 669 of 672 problems of PutnamBench in Lean [S-R]. No source runs such
  an agent in Isabelle or in Rocq.

### 6.2 What the harness must do on each route

| | Route 1 | Route 2 |
|---|---|---|
| The record | The harness builds it from three statements, and it reports where they do not agree | It exists. It is the condition in the logic of Why3 |
| The main check | Do the three statements say the same? | Does each rule keep the meaning of each operation? |
| A cheap test for it | The value of each side on small numbers; the report of the differences of types | The value of each operation on small numbers in each proof assistant, as in section 5.5 |
| The gap report | The library that a statement needs; a concept that one author names and another carries | The theories of the tool; the axioms under an "if"; an operation that a library lacks |

- The defect of section 5.5 is the case that the owner's idea names: a conversion that does
  not keep the meaning. A test of four values, `7` and `-7` by `2` and by `-2`, finds it.
- The examples of route 1 show that the same problem exists there, with persons in the place of
  rules.

### 6.3 What option B leaves out

Route 3 stays the kind that the harness has not seen, for the test (survey R). Routes 4 and 5
are not in the first version. Route 5 is not wholly out, because half of PutnamBench has an
answer to find.

## 7. Sources, and what was not checked

**Repositories [F].**

- PutnamBench, https://github.com/trishullab/PutnamBench, commit
  `5fb50bbcdc24954889e571005dee91c199384360` of 8 December 2026.
- NTP4VC, https://github.com/xqyww123/NTP4VC, commit
  `3ff8817c0fb04a5ef472a62a0fa5cd7a7934afe3` of 9 August 2026. Its README says that the paper
  is accepted at ICLR 2026.

**Run [R].** Lean 4.36.0-rc2 with Mathlib `e1545ebe`. Isabelle2026. Rocq 9.1.1, alone and with
std++ 1.12.0 and its bit-vector package in a container that was removed after the run.

**Not checked.**

- The 44 conditions with the division of C were not compiled. The claim about them rests on
  the rule file, on the text of the conditions, and on the two examples.
- No other rule was examined.
- The condition from C code of section 5.3 was read and not run.
- The numbers of the papers are from survey Q and survey R.
- The five problems and the one program are the choice of the writer.

## Appendix A. The Lean file

Checked with Lean 4.36.0-rc2 and Mathlib on 13 December 2026. The command is `lake env lean
OptionB.lean` in the folder of Mathlib. Lean gives four warnings, one for each `sorry` of the
benchmark.

```lean
/-
Option B showcase, Lean 4 with Mathlib.

Route 1: a statement already. Five problems of PutnamBench.
Route 2: a statement that a tool derives from a program and its specification.
One verification condition of the data of NTP4VC.

Each statement is the text of the benchmark. A script copied it. A proof after
`:= by` is new. A statement that ends with `sorry` is open, as in the benchmark.

Checked on 13 December 2026 with the Lean and the Mathlib of this machine:
  lake env lean OptionB.lean        (in the folder of Mathlib)
Lean gives the warning "declaration uses 'sorry'" for each open statement.
-/
import Mathlib

/-! # Route 1. Five problems of PutnamBench -/

section putnam_2001_a1
open Topology Filter

/--
Consider a set $S$ and a binary operation $*$, i.e., for each $a,b\in S$, $a*b\in S$.  Assume $(a*b)*a=b$ for all $a,b\in S$.  Prove that $a*(b*a)=b$ for all $a,b\in S$.
-/
theorem putnam_2001_a1
(S : Type*)
[Mul S]
(hS : ∀ a b : S, (a * b) * a = b)
: ∀ a b : S, a * (b * a) = b := by
  intro a b
  have h := hS (b * a) b
  rw [hS b a] at h
  exact h
end putnam_2001_a1

section putnam_1988_b1
open Set Filter Topology

/--
A \emph{composite} (positive integer) is a product $ab$ with $a$ and $b$ not necessarily distinct integers in $\{2,3,4,\dots\}$. Show that every composite is expressible as $xy+xz+yz+1$, with $x,y,z$ positive integers.
-/
theorem putnam_1988_b1
: ∀ a ≥ 2, ∀ b ≥ 2, ∃ x y z : ℤ, x > 0 ∧ y > 0 ∧ z > 0 ∧ a * b = x * y + x * z + y * z + 1 := by
  intro a ha b hb
  exact ⟨a - 1, b - 1, 1, by omega, by omega, by omega, by ring⟩
end putnam_1988_b1

section putnam_2001_a5
open Topology Filter Polynomial Set

/--
Prove that there are unique positive integers $a$, $n$ such that $a^{n+1}-(a+1)^n=2001$.
-/
theorem putnam_2001_a5
: ∃! an : ℤ × ℕ, let (a, n) := an; a > 0 ∧ n > 0 ∧ a^(n+1) - (a+1)^n = 2001 :=
sorry
end putnam_2001_a5

section putnam_2000_b2
open Topology Filter Nat

/--
Prove that the expression
\[
\frac{gcd(m,n)}{n}\binom{n}{m}
\]
is an integer for all pairs of integers $n\geq m\geq 1$.
-/
theorem putnam_2000_b2
: (∀ m n : ℕ, m ≥ 1 → n ≥ m → n ∣ Nat.gcd m n * Nat.choose n m) :=
sorry
end putnam_2000_b2

section putnam_1986_a2
abbrev putnam_1986_a2_solution : ℕ := sorry
-- 3
/--
What is the units (i.e., rightmost) digit of
\[
\left\lfloor \frac{10^{20000}}{10^{100}+3}\right\rfloor ?
\]
-/
theorem putnam_1986_a2
: (Nat.floor ((10 ^ 20000 : ℝ) / (10 ^ 100 + 3)) % 10 = putnam_1986_a2_solution) :=
sorry
end putnam_1986_a2

/-! # Route 2. One verification condition of NTP4VC

The source is the program `division` of the file `division.mlw`. The file of
NTP4VC imports two files of its own library (`Why3.Base`, `Why3.why3.Ref.Ref`)
and opens `Lean4Why3`. This statement needs nothing from them, so the lines are
left out here. The line `open Classical` is from the file. -/

section route2
open Classical
namespace division_Division_divisionqtvc
theorem division'vc (a : ℤ) (b : ℤ) (fact0 : (0 : ℤ) ≤ a) (fact1 : (0 : ℤ) < b) : (0 : ℤ) * b + a = a ∧ (0 : ℤ) ≤ a ∧ (∀(r : ℤ) (q : ℤ), q * b + r = a ∧ (0 : ℤ) ≤ r → (if b ≤ r then ((0 : ℤ) ≤ r ∧ r - b < r) ∧ (q + (1 : ℤ)) * b + (r - b) = a ∧ (0 : ℤ) ≤ r - b else ∃(r1 : ℤ), q * b + r1 = a ∧ (0 : ℤ) ≤ r1 ∧ r1 < b))
  := by grind
end division_Division_divisionqtvc
end route2

/-! # What division means on the integers

`/` and `%` are the Euclidean division. `Int.tdiv` and `Int.tmod` round toward
zero, as the language C does. `Int.fdiv` and `Int.fmod` round down. -/

example : (-7 : Int) / 2 = -4 := by decide
example : (-7 : Int) % 2 = 1 := by decide
example : (7 : Int) / (-2) = -3 := by decide
example : (7 : Int) % (-2) = 1 := by decide
example : Int.tdiv (-7) 2 = -3 := by decide
example : Int.tmod (-7) 2 = -1 := by decide
example : Int.fdiv 7 (-2) = -4 := by decide
example : Int.fmod 7 (-2) = -1 := by decide
```

## Appendix B. The Isabelle theory

Checked with Isabelle2026 on 13 December 2026. The command is `isabelle build -D .` in a folder
with the theory and this file `ROOT`.

```
session OptionB = HOL +
  options [quick_and_dirty]
  theories
    OptionB
```

```isabelle
(*
  Option B showcase, Isabelle/HOL.

  Route 1: a statement already. Five problems of PutnamBench.
  Route 2: a statement that a tool derives from a program and its
  specification. One verification condition of the data of NTP4VC.

  Each statement is the text of the benchmark. A script copied it. A proof is
  new. A statement that ends with "sorry" is open, as in the benchmark, and the
  file ROOT sets the option quick_and_dirty so that Isabelle accepts it.

  Checked with Isabelle2026 on 13 December 2026:  isabelle build -D .
*)

theory OptionB imports Complex_Main
begin

section \<open>Route 1. Five problems of PutnamBench\<close>

subsection \<open>putnam_2001_a1\<close>

theorem putnam_2001_a1:
  fixes op :: "'a => 'a => 'a"
  assumes hop : "\<forall>a b :: 'a. op (op a b) a = b"
  shows "\<forall>a b :: 'a. op a (op b a) = b"
  using hop by metis

subsection \<open>putnam_1988_b1\<close>

theorem putnam_1988_b1:
  shows "\<forall> (a :: int) \<ge> 2. \<forall> (b :: int) \<ge> 2. \<exists> x y z:: int. x > 0 \<and> y > 0 \<and> z > 0 \<and>  a * b = x * y + x * z + y * z + 1"
  proof (intro allI impI)
  fix a b :: int
  assume "a \<ge> 2" and "b \<ge> 2"
  then have "a - 1 > 0 \<and> b - 1 > 0 \<and> (1::int) > 0 \<and>
      a * b = (a - 1) * (b - 1) + (a - 1) * 1 + (b - 1) * 1 + 1"
    by (simp add: algebra_simps)
  then show "\<exists> x y z:: int. x > 0 \<and> y > 0 \<and> z > 0 \<and>  a * b = x * y + x * z + y * z + 1"
    by blast
qed

subsection \<open>putnam_2001_a5\<close>

theorem putnam_2001_a5:
  shows "\<exists>! (a :: int). \<exists>! (n :: nat). a > 0 \<and> n > 0 \<and> a^(n+1) - (a+1)^n = 2001"
  sorry

subsection \<open>putnam_2000_b2\<close>

theorem putnam_2000_b2:
  shows "\<forall>m n::nat. (m \<ge> 1 \<longrightarrow> n \<ge> m \<longrightarrow> n dvd ((gcd m n) * (n choose m)))"
  sorry

subsection \<open>putnam_1986_a2\<close>

definition putnam_1986_a2_solution::nat where "putnam_1986_a2_solution \<equiv> undefined"
(* 3 *)
theorem putnam_1986_a2:
  shows "putnam_1986_a2_solution = \<lfloor>(10^20000) / (10^100 + 3)\<rfloor> mod 10"
  sorry

section \<open>Route 2. One verification condition of NTP4VC\<close>

text \<open>
  The source is the program "division" of the file division.mlw. The theory of
  NTP4VC imports two theories of its own library (NTP4Verif.NTP4Verif and
  Why3STD.Ref_Ref). This statement needs nothing from them, so this theory does
  not import them. Sledgehammer found the proof of the third part.
\<close>

theorem division'vc:
  fixes a :: "int"
  fixes b :: "int"
  assumes fact0: "(0 :: int) \<le> a"
  assumes fact1: "(0 :: int) < b"
  shows "(0 :: int) * b + a = a"
  and "(0 :: int) \<le> a"
  and "\<forall>(r :: int) (q :: int). q * b + r = a \<and> (0 :: int) \<le> r \<longrightarrow> (if b \<le> r then ((0 :: int) \<le> r \<and> r - b < r) \<and> (q + (1 :: int)) * b + (r - b) = a \<and> (0 :: int) \<le> r - b else \<exists>(r1 :: int). q * b + r1 = a \<and> (0 :: int) \<le> r1 \<and> r1 < b)"
  subgoal by simp
  subgoal by (rule fact0)
  subgoal using fact1 by (smt (verit) left_diff_distrib' mult_cancel_right1)
  done


section \<open>What division means on the integers\<close>

text \<open>div rounds down, and mod has the sign of the divisor.\<close>

lemma "(-7::int) div 2 = -4" by simp
lemma "(-7::int) mod 2 = 1" by simp
lemma "(7::int) div (-2) = -4" by simp
lemma "(7::int) mod (-2) = -1" by simp

text \<open>
  Isabelle has no constant for the division of the language C, and none for
  the Euclidean division with a negative divisor. NTP4VC defines them in its
  theory NTP4Verif. The four definitions below are the text of that theory.
\<close>

definition ediv :: "int \<Rightarrow> int \<Rightarrow> int" (infixl "ediv" 70) where
  "a ediv b = sgn b * (a div \<bar>b\<bar>)"

definition emod :: "int \<Rightarrow> int \<Rightarrow> int" (infixl "emod" 70) where
  "a emod b = a mod \<bar>b\<bar>"

definition cdiv :: "int \<Rightarrow> int \<Rightarrow> int" (infixl "cdiv" 70) where
  "a cdiv b = sgn a * sgn b * (\<bar>a\<bar> div \<bar>b\<bar>)"

definition cmod :: "int \<Rightarrow> int \<Rightarrow> int" (infixl "cmod" 70) where
  "a cmod b = sgn a * (\<bar>a\<bar> mod \<bar>b\<bar>)"

lemma "(-7) cdiv 2 = -3" by (simp add: cdiv_def)
lemma "(-7) cmod 2 = -1" by (simp add: cmod_def)
lemma "7 ediv (-2) = -3" by (simp add: ediv_def)
lemma "7 emod (-2) = 1" by (simp add: emod_def)

end
```

## Appendix C. The Rocq files, with the standard library

Checked with Rocq 9.1.1 on 13 December 2026. Each file is a file of PutnamBench. The proof in
the first two files is new. Rocq gives a warning for the form of the lines `Require Import`.

`putnam_2001_a1.v`

```coq
Require Import Ensembles RelationClasses.
Theorem putnam_2001_a1
    (A : Type)
    (op : A->A->A)
    (hop : forall (a b: A), op (op a b) a = b)
    : forall (a b: A), op a (op b a) = b.
Proof.
  intros a b.
  pose proof (hop (op b a) b) as H.
  rewrite (hop b a) in H.
  exact H.
Qed.
```

`putnam_1988_b1.v`

```coq
From Stdlib Require Import Lia.
Require Import ZArith Znumtheory.
Open Scope Z.
Theorem putnam_1988_b1
    : forall (n: Z), n > 3 /\ ~ prime n -> exists (a b c: Z), a > 0 /\ b > 0 /\ c > 0 /\ n = a * b + b * c + c * a + 1.    
Proof.
  intros n [Hn Hnp].
  destruct (not_prime_divide n) as [m [[Hm1 Hm2] [q Hq]]]; [lia | exact Hnp |].
  exists (m - 1), (q - 1), 1.
  assert (q > 1) by nia.
  repeat split; lia.
Qed.
```

`putnam_2001_a5.v`

```coq
Require Import Nat.
Theorem putnam_2001_a5 
    : exists! (a n: nat), a > 0 /\ n > 0 /\ a ^ (n + 1) - (a + 1) ^ n = 2001.
Proof. Admitted.
```

`putnam_2000_b2.v`

```coq
Require Import Nat Reals.
Open Scope R.
Theorem putnam_2000_b2 
    : forall (n m: nat), and (ge n m) (ge m 1) -> exists (c: Z), (INR (gcd m n) / INR n) * Binomial.C n m = IZR c.
Proof. Admitted.
```

`putnam_1986_a2.v`

```coq
Require Import Nat.
Definition putnam_1986_a2_solution := 3.
Theorem putnam_1986_a2
    : (10 ^ (20000) / (10 ^ (100) + 3)) mod 10 = putnam_1986_a2_solution.
Proof. Admitted.
```

`Division_meaning.v`

```coq
(* What division means on the integers, in the standard library of Rocq. *)
From Stdlib Require Import ZArith Zeuclid.
Open Scope Z_scope.

(* "/" and "mod" round down, and "mod" has the sign of the divisor. *)
Example div_down : -7 / 2 = -4.            Proof. reflexivity. Qed.
Example mod_down : -7 mod 2 = 1.           Proof. reflexivity. Qed.
Example div_down_neg : 7 / -2 = -4.        Proof. reflexivity. Qed.
Example mod_down_neg : 7 mod -2 = -1.      Proof. reflexivity. Qed.

(* Z.quot and Z.rem round toward zero, as the language C does. *)
Example quot_c : Z.quot (-7) 2 = -3.       Proof. reflexivity. Qed.
Example rem_c : Z.rem (-7) 2 = -1.         Proof. reflexivity. Qed.
Example quot_7_2 : Z.quot 7 2 = 3.         Proof. reflexivity. Qed.
Example rem_7_2 : Z.rem 7 2 = 1.           Proof. reflexivity. Qed.

(* ZEuclid is the Euclidean division. *)
Example ediv : ZEuclid.div 7 (-2) = -3.    Proof. reflexivity. Qed.
Example emod : ZEuclid.modulo 7 (-2) = 1.  Proof. reflexivity. Qed.

(* The remainder of a division by 1 is 0. So a statement that the remainder of
   a division by 1 is the number itself is false. *)
Example rem_by_one : Z.rem 1 1 = 0.        Proof. reflexivity. Qed.

Lemma remainder_is_not_the_number : (forall a : Z, Z.rem a 1 = a) -> False.
Proof.
  intros H. pose proof (H 1) as H1. vm_compute in H1. discriminate H1.
Qed.
```

## Appendix D. The Rocq files, with std++

Checked with Rocq 9.1.1, std++ 1.12.0 and its bit-vector package on 13 December 2026. The three
library files `Why3/Base.v`, `Why3/why3/Ref/Ref.v` and `Why3/Qed/Qed.v` are files of NTP4VC,
and they are not copied here.

The condition of the division program with a proof:

```coq
From Stdlib Require Import Strings.String.
From Stdlib Require Import String Ascii.
From Stdlib Require Arith.
From stdpp Require Import base.
From stdpp Require Import fin_maps.
From stdpp Require Import gmap.
From stdpp Require Import base gmultiset.
From Stdlib Require Classical.
From Stdlib Require Import ZArith.
From stdpp.bitvector Require Import definitions tactics.
From Stdlib Require Import Sorting.Sorted.
From Stdlib Require Import Reals.Rbasic_fun.
From Stdlib Require Import Reals.Abstract.ConstructiveAbs.
From Stdlib Require Import Reals.Rdefinitions.
From stdpp Require Import list_relations.
From stdpp Require Import list_numbers.
From stdpp Require Import functions.
From Stdlib Require Import ClassicalEpsilon.
From stdpp Require Import base decidable.
From Stdlib Require Import ZArith.Zeuclid.
From Stdlib Require Import ZArith.Znumtheory.
From stdpp Require Import propset.
From Stdlib Require Import Reals.
Require Import Why3.Base.
Require Import Why3.why3.Ref.Ref.
From Stdlib Require Import Lia.
Open Scope Z_scope.
(* The statement is the one of NTP4VC, with no change. The proof is new. *)
Theorem division'vc (a : Z) (b : Z) (fact0 : 0%Z ≤ a) (fact1 : 0%Z < b) : 0%Z * b + a = a ∧ 0%Z ≤ a ∧ (∀(r : Z) (q : Z), q * b + r = a ∧ 0%Z ≤ r -> (if decide (b ≤ r) then (0%Z ≤ r ∧ r - b < r) ∧ (q + 1%Z) * b + (r - b) = a ∧ 0%Z ≤ r - b else ∃(r1 : Z), q * b + r1 = a ∧ 0%Z ≤ r1 ∧ r1 < b)).
Proof.
  split; [lia|]. split; [lia|].
  intros r q [H Hr].
  destruct (decide (b ≤ r)) as [Hb|Hb].
  - lia.
  - exists r. lia.
Qed.
Print Assumptions division'vc.
```

The check of the axiom:

```coq
From Stdlib Require Import ZArith.
Require Import Why3.Base.
Require Import Why3.Qed.Qed.
Open Scope Z_scope.

(* In the standard library the remainder of a division by 1 is 0, and the
   quotient of a division by 1 is the number itself. *)
Example rem_by_one : Z.rem 1 1 = 0.
Proof. reflexivity. Qed.

Example quot_by_one : Z.quot 1 1 = 1.
Proof. reflexivity. Qed.

(* The generated library of NTP4VC has this axiom about the remainder. *)
Check cdiv_neutral.
Check cdiv_inv.

(* So the library proves False. *)
Theorem the_library_proves_False : False.
Proof.
  pose proof (cdiv_neutral 1) as H.
  vm_compute in H.
  discriminate H.
Qed.

Print Assumptions the_library_proves_False.
```

The script of the run:

```bash
#!/bin/bash
# In a throwaway container: install std++, compile three support files of
# NTP4VC with no change, then the condition of the division program and two
# files of the writer.
rocq --version
echo "== opam repositories"
opam repo list 2>&1 | tail -6
echo "== install std++"
for pkg in coq-stdpp coq-stdpp-bitvector; do
  for try in 1 2 3; do
    if opam install -y "$pkg" > "/tmp/opam-$pkg-$try.log" 2>&1; then echo "installed $pkg (try $try)"; break; fi
    echo "try $try of $pkg failed:"; tail -12 "/tmp/opam-$pkg-$try.log"; sleep 5
  done
done
echo "== std++ version"
opam list 2>/dev/null | grep -i stdpp
mkdir -p /tmp/w && cd /tmp/w && cp -r /src/* . && find . -name '*.v' -exec sed -i 's/\r$//' {} +
set -e
echo "== Why3/Base.v";            rocq compile -Q Why3 Why3 Why3/Base.v
echo "== Why3/why3/Ref/Ref.v";    rocq compile -Q Why3 Why3 Why3/why3/Ref/Ref.v
echo "== Why3/Qed/Qed.v";         rocq compile -Q Why3 Why3 Why3/Qed/Qed.v
echo "== the condition of NTP4VC, as it is"
rocq compile -Q Why3 Why3 division_Division_divisionqtvc.v
echo "== the same statement with a proof"
rocq compile -Q Why3 Why3 division_proved.v
echo "== the library and the axiom cdiv_neutral"
rocq compile -Q Why3 Why3 inconsistent.v
echo "ALL-DONE"
```

Its output, without the warnings:

```
The Rocq Prover, version 9.1.1
compiled with OCaml 4.14.2
== opam repositories
<><> Repository configuration for switch 4.14.2+flambda <><><><><><><><><><><><>
 1 rocq-released https://coq.inria.fr/opam/released
 2 default       https://opam.ocaml.org
== install std++
installed coq-stdpp (try 1)
installed coq-stdpp-bitvector (try 1)
== std++ version
coq-stdpp            1.12.0         An extended "Standard Library" for Coq
coq-stdpp-bitvector  1.12.0         A library for bitvectors based on std++
== Why3/Base.v
== Why3/why3/Ref/Ref.v
== Why3/Qed/Qed.v
== the condition of NTP4VC, as it is
== the same statement with a proof
Axioms:
constructive_indefinite_description :
  ∀ (A : Type) (P : A → Prop), (∃ x : A, P x) → {x : A | P x}
classic : ∀ P : Prop, P ∨ ¬ P
== the library and the axiom cdiv_neutral
cdiv_neutral
     : forall a : Z, Z.rem a 1 = a
cdiv_inv
     : forall a : Z, a <> 0 -> Z.rem a a = 1
Axioms:
cdiv_neutral : forall a : Z, Z.rem a 1 = a
ALL-DONE
```

## Appendix E. The counting script

```python
"""Measures on the public files of PutnamBench and NTP4VC.

Usage: python -I -X utf8 stats.py <putnambench dir> <ntp4vc dir> <dir with the three manifests>

A statement is the text from the keyword `theorem` (or `Theorem`) to the end
marker of the open proof (`sorry`, `Admitted.`). The script counts characters
after it joins runs of white space into one space.
"""
import io
import os
import re
import statistics
import sys

PB, NTP, LST = sys.argv[1], sys.argv[2], sys.argv[3]


def rd(path):
    return io.open(path, encoding="utf-8", errors="replace").read()


def statement(text, kind):
    if kind == "lean":
        m = re.search(r"^theorem\b.*?(?=:=\s*(by\s+)?sorry|\bsorry\b)", text, re.S | re.M)
    elif kind == "isabelle":
        m = re.search(r"^\s*theorem\b.*?(?=\bsorry\b)", text, re.S | re.M)
    else:
        m = re.search(r"^\s*Theorem\b.*?(?=Proof\.|Admitted\.)", text, re.S | re.M)
    if not m:
        return None
    return re.sub(r"\s+", " ", m.group(0)).strip()


def describe(name, lengths, missing):
    lengths = sorted(lengths)
    q = statistics.quantiles(lengths, n=4)
    print(f"{name:34s} n={len(lengths):4d} missing={missing:3d} "
          f"min={lengths[0]:6d} q1={q[0]:8.0f} median={statistics.median(lengths):8.0f} "
          f"q3={q[2]:8.0f} max={lengths[-1]:7d}")


print("== PutnamBench: characters in a statement ==")
for kind, sub, ext in (("lean", "lean4/src", ".lean"), ("isabelle", "isabelle", ".thy"), ("coq", "coq/src", ".v")):
    lengths, missing = [], 0
    folder = os.path.join(PB, sub)
    for fn in sorted(os.listdir(folder)):
        if not (fn.startswith("putnam_") and fn.endswith(ext)):
            continue
        st = statement(rd(os.path.join(folder, fn)), kind)
        if st is None:
            missing += 1
        else:
            lengths.append(len(st))
    describe("PutnamBench " + kind, lengths, missing)

print("== NTP4VC: characters in a statement ==")
for kind, lst in (("lean", "test_set.lean.txt.lst"), ("isabelle", "test_set.isabelle.lst"), ("rocq", "test_set.rocq.lst")):
    groups = {"pearl": [], "frama_c": []}
    missing = 0
    for rel in rd(os.path.join(LST, lst)).split():
        st = statement(rd(os.path.join(NTP, rel)), kind)
        group = "pearl" if "/pearl/" in rel else "frama_c"
        if st is None:
            missing += 1
        else:
            groups[group].append(len(st))
    describe("NTP4VC " + kind + " all", groups["pearl"] + groups["frama_c"], missing)
    describe("NTP4VC " + kind + " pearl", groups["pearl"], 0)
    describe("NTP4VC " + kind + " frama_c", groups["frama_c"], 0)

print("== PutnamBench: which problems exist in which language ==")
names = {}
for kind, sub, ext in (("lean", "lean4/src", ".lean"), ("isabelle", "isabelle", ".thy"), ("coq", "coq/src", ".v")):
    names[kind] = {fn[: -len(ext)] for fn in os.listdir(os.path.join(PB, sub)) if fn.startswith("putnam_") and fn.endswith(ext)}
print({k: len(v) for k, v in names.items()})
print("in all three:", len(names["lean"] & names["isabelle"] & names["coq"]))
print("lean and isabelle:", len(names["lean"] & names["isabelle"]))
print("lean only:", len(names["lean"] - names["isabelle"] - names["coq"]))
print("isabelle, not lean:", len(names["isabelle"] - names["lean"]))
print("coq, not lean:", len(names["coq"] - names["lean"]))

print("== PutnamBench Coq: libraries that a file names ==")
libs = {"mathcomp": 0, "Coquelicot": 0, "GeoCoq": 0, "Reals": 0, "stdlib only": 0}
other = {}
for fn in names["coq"]:
    t = rd(os.path.join(PB, "coq/src", fn + ".v"))
    hit = False
    for key in ("mathcomp", "Coquelicot", "GeoCoq"):
        if key in t:
            libs[key] += 1
            hit = True
    if re.search(r"\bReals\b", t):
        libs["Reals"] += 1
    if not hit:
        libs["stdlib only"] += 1
print(libs)

print("== PutnamBench Isabelle: imports ==")
imports = {}
for fn in names["isabelle"]:
    t = rd(os.path.join(PB, "isabelle", fn + ".thy"))
    m = re.search(r"\bimports\b(.*?)\bbegin\b", t, re.S)
    for imp in re.findall(r'"([^"]+)"|([A-Za-z_][\w.\-]*)', m.group(1) if m else ""):
        name = imp[0] or imp[1]
        imports[name] = imports.get(name, 0) + 1
for name, n in sorted(imports.items(), key=lambda kv: -kv[1])[:14]:
    print(f"  {n:4d}  {name}")

print("== PutnamBench: problems with an answer to find ==")
for kind, sub, ext in (("lean", "lean4/src", ".lean"), ("isabelle", "isabelle", ".thy"), ("coq", "coq/src", ".v")):
    n = sum(1 for fn in names[kind] if "_solution" in rd(os.path.join(PB, sub, fn + ext)))
    print(f"  {kind}: {n} of {len(names[kind])}")

print("== PutnamBench Lean: files with the line import Mathlib ==")
print(sum(1 for fn in names["lean"] if "import Mathlib" in rd(os.path.join(PB, "lean4/src", fn + ".lean"))), "of", len(names["lean"]))

print("== PutnamBench Isabelle: sessions that a theory names ==")
sessions, only_main = {}, 0
for fn in names["isabelle"]:
    t = rd(os.path.join(PB, "isabelle", fn + ".thy"))
    m = re.search(r"\bimports\b(.*?)\bbegin\b", t, re.S)
    found = {(a or b).split(".")[0] for a, b in re.findall(r'"([^"]+)"|([A-Za-z_][\w.\-]*)', m.group(1)) if (a or b).startswith("HOL-")}
    if not found:
        only_main += 1
    for name in found:
        sessions[name] = sessions.get(name, 0) + 1
print("only Complex_Main:", only_main, dict(sorted(sessions.items(), key=lambda kv: -kv[1])))

print("== PutnamBench Rocq: files that name MathComp, Coquelicot or GeoCoq ==")
n = sum(1 for fn in names["coq"] if re.search("mathcomp|Coquelicot|GeoCoq", rd(os.path.join(PB, "coq/src", fn + ".v"))))
print(n, "of", len(names["coq"]), "; none of them:", len(names["coq"]) - n)
print("Rocq files with no Lean file:", sorted(names["coq"] - names["lean"]))

print("== NTP4VC: counts in the 600 files of each language ==")
texts = {}
for kind, lst in (("lean", "test_set.lean.txt.lst"), ("isabelle", "test_set.isabelle.lst"), ("rocq", "test_set.rocq.lst")):
    texts[kind] = {rel: rd(os.path.join(NTP, rel)) for rel in rd(os.path.join(LST, lst)).split()}


def count(kind, pattern):
    return sum(1 for t in texts[kind].values() if re.search(pattern, t))


def key(rel):
    return re.sub(r"/(lean|isabelle|rocq)/", "/X/", rel).rsplit(".", 1)[0]


print("groups:", {g: sum(1 for r in texts["lean"] if "/" + g + "/" in r) for g in ("pearl", "frama_c")})
sources = {re.sub(r"_vcg/lean/.*", "", r) for r in texts["lean"]}
print("source files:", len(sources), {g: sum(1 for s in sources if "/" + g + "/" in s) for g in ("pearl", "frama_c")})
print("lean, open Classical:", count("lean", r"open Classical"))
print("rocq, From stdpp:", count("rocq", r"From stdpp"))
print("an if on a proposition: lean", count("lean", r"\(if |[^a-z]if "), "; rocq, if decide", count("rocq", r"if decide"))
print("the library Qed: lean", count("lean", r"import Why3\.Qed\.Qed"), "; isabelle", count("isabelle", r"Qed_Qed"),
      "; rocq", count("rocq", r"Require Import Why3\.Qed\.Qed"))
c = {"lean": {key(r) for r, t in texts["lean"].items() if re.search(r"Int\.tdiv|Int\.tmod", t)},
     "isabelle": {key(r) for r, t in texts["isabelle"].items() if re.search(r" cdiv | cmod ", t)},
     "rocq": {key(r) for r, t in texts["rocq"].items() if re.search(r"Z\.rem|Z\.quot", t)}}
print("the division of C:", {k: len(v) for k, v in c.items()},
      "; the same conditions in the three:", c["lean"] == c["isabelle"] == c["rocq"],
      "; by group:", {g: sum(1 for r in c["rocq"] if "/" + g + "/" in r) for g in ("pearl", "frama_c")})
print("lean: tdiv", count("lean", r"Int\.tdiv"), "tmod", count("lean", r"Int\.tmod"),
      "; rocq: Z.rem", count("rocq", r"Z\.rem"), "Z.quot", count("rocq", r"Z\.quot"),
      "; isabelle: cdiv", count("isabelle", r" cdiv "), "cmod", count("isabelle", r" cmod "))
```

Its output:

```
== PutnamBench: characters in a statement ==
PutnamBench lean                   n= 672 missing=  0 min=    66 q1=     176 median=     226 q3=     320 max=   1179
PutnamBench isabelle               n= 640 missing=  0 min=    90 q1=     260 median=     345 q3=     530 max=   2269
PutnamBench coq                    n= 412 missing=  0 min=    74 q1=     192 median=     254 q3=     344 max=    908
== NTP4VC: characters in a statement ==
NTP4VC lean all                    n= 600 missing=  0 min=   104 q1=     831 median=    1558 q3=    3366 max=  32596
NTP4VC lean pearl                  n= 300 missing=  0 min=   104 q1=     832 median=    2066 q3=    5010 max=  32596
NTP4VC lean frama_c                n= 300 missing=  0 min=   167 q1=     831 median=    1370 q3=    2352 max=  12363
NTP4VC isabelle all                n= 600 missing=  0 min=    98 q1=    1038 median=    1854 q3=    3737 max=  32179
NTP4VC isabelle pearl              n= 300 missing=  0 min=    98 q1=     953 median=    2380 q3=    5363 max=  32179
NTP4VC isabelle frama_c            n= 300 missing=  0 min=   273 q1=    1053 median=    1660 q3=    2906 max=  13084
NTP4VC rocq all                    n= 600 missing=  0 min=    84 q1=     662 median=    1277 q3=    2752 max=  27192
NTP4VC rocq pearl                  n= 300 missing=  0 min=    84 q1=     739 median=    1834 q3=    4241 max=  27192
NTP4VC rocq frama_c                n= 300 missing=  0 min=   143 q1=     637 median=    1050 q3=    1850 max=   8305
== PutnamBench: which problems exist in which language ==
{'lean': 672, 'isabelle': 640, 'coq': 412}
in all three: 410
lean and isabelle: 640
lean only: 32
isabelle, not lean: 0
coq, not lean: 2
== PutnamBench Coq: libraries that a file names ==
{'mathcomp': 204, 'Coquelicot': 178, 'GeoCoq': 5, 'Reals': 194, 'stdlib only': 38}
== PutnamBench Isabelle: imports ==
   640  Complex_Main
    78  HOL-Analysis.Finite_Cartesian_Product
    72  HOL-Computational_Algebra.Polynomial
    53  HOL-Analysis.Derivative
    43  HOL-Analysis.Interval_Integral
    38  HOL-Analysis.Lebesgue_Measure
    25  HOL-Computational_Algebra.Primes
    21  HOL-Number_Theory.Cong
    17  HOL-Analysis.Set_Integral
    15  HOL-Combinatorics.Permutations
    14  HOL-Analysis.Elementary_Metric_Spaces
    14  HOL-Analysis.Determinants
    12  HOL-Analysis.Linear_Algebra
     9  HOL-Library.Cardinality
== PutnamBench: problems with an answer to find ==
  lean: 346 of 672
  isabelle: 325 of 640
  coq: 206 of 412
== PutnamBench Lean: files with the line import Mathlib ==
672 of 672
== PutnamBench Isabelle: sessions that a theory names ==
only Complex_Main: 299 {'HOL-Analysis': 215, 'HOL-Computational_Algebra': 95, 'HOL-Number_Theory': 22, 'HOL-Library': 21, 'HOL-Algebra': 17, 'HOL-Combinatorics': 15, 'HOL-Probability': 1}
== PutnamBench Rocq: files that name MathComp, Coquelicot or GeoCoq ==
374 of 412 ; none of them: 38
Rocq files with no Lean file: ['putnam_1987_a3', 'putnam_1996_a1']
== NTP4VC: counts in the 600 files of each language ==
groups: {'pearl': 300, 'frama_c': 300}
source files: 202 {'pearl': 103, 'frama_c': 99}
lean, open Classical: 600
rocq, From stdpp: 600
an if on a proposition: lean 258 ; rocq, if decide 258
the library Qed: lean 300 ; isabelle 300 ; rocq 300
the division of C: {'lean': 44, 'isabelle': 44, 'rocq': 44} ; the same conditions in the three: True ; by group: {'pearl': 37, 'frama_c': 7}
lean: tdiv 35 tmod 19 ; rocq: Z.rem 35 Z.quot 19 ; isabelle: cdiv 35 cmod 19
```
