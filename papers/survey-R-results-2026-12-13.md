# Survey R: route 3, a program written as functions of the logic

13 December 2026.

## 1. The question and the method

**The question.** On 13 December 2026 the owner wrote: "Lets give a research on route 3 and give
me showcase and full explanations for me, with examples". Route 3 is the third of the five
routes of survey Q, section 9.3: "The program is written as functions of the logic, and the
statement is its contract". The survey asks five things.

1. What is route 3, and how does it differ from route 2 and from route 4?
2. Where do Lean, Isabelle and Rocq differ when they hold one problem of route 3?
3. Which sets of problems exist on route 3, and in which proof assistants?
4. What do provers reach on these sets?
5. How does real code reach route 3?

**The method.** This is a small survey. It has five sources.

- Six web searches on 13 December 2026. The writer read the summaries of the results only.
- Four readers, which are agents that fetch a page and report quotations. They opened the papers
  of VERINA, Eureka, miniCodeProps and EasyProver, the public pages of Aeneas and AutoCorrode,
  and six pages of the documentation of Rocq 9.0. The writer opened no paper.
- The source files of two libraries on the owner's machine, which are the core library of Lean
  4.36.0 and the distribution of Isabelle2026.
- Six examples that the writer wrote in Lean, in Isabelle and in Rocq. Lean 4.36.0 checked the
  Lean file, Isabelle2026 checked the Isabelle theory, and Rocq 9.1.1 checked the Rocq file.
  Rocq ran in a container of the image `rocq/rocq-prover:9.1`.
- Survey Q of this repository (12 and 13 December 2026).

**Tags.**

- **[R]** a proof assistant ran the text on 13 December 2026. Lean 4.36.0, Isabelle2026 or Rocq
  9.1.1 accepted it, or rejected it with the message that the survey gives.
- **[F]** the writer read a source file of Lean 4.36.0 or of Isabelle2026 on the owner's
  machine.
- **[P]** a reader opened the source on 13 December 2026 and reported the words or the numbers.
  For the documentation of Rocq the reader could report short excerpts only.
- **[Q]** from survey Q.
- **[S]** from the summary of a search result, or from the summary that a reader gave of a part
  that it did not quote. The words were not seen.
- **[M]** from the memory of the writer. Not checked.
- **[A]** arithmetic of the writer on numbers of a source.

**Limits.** Each [S] and each [M] item needs a read before a document cites it. The pages of
the documentation of Rocq are for version 9.0, and the Rocq file ran on version 9.1.1. The six
examples are small programs that the writer chose. They show that a difference exists. They do
not show how often it occurs, and the survey gives no rate of its own.

## 2. The answer in short

- **On route 3 the statement contains the name of the program.** So the record of a problem must
  carry the definition of the program, and each proof assistant must accept that definition
  before it can hold the statement. Routes 1 and 2 have no such step.
- **The definition is the place where the three proof assistants differ most.** In the six
  examples, Rocq's command `Fixpoint` cannot accept one recursive function that Lean and
  Isabelle accept with no help [R]. Isabelle rejects one datatype that Rocq accepts and that
  Lean accepts in a second form only [R].
- **A named concept of a contract exists in each library in another form.** "Sorted" is one
  inductive predicate in Lean, a recursive function in Isabelle, and three inductive predicates
  in Rocq. "Permutation" is an inductive relation in Lean and in Rocq, and it is the equality of
  two multisets in Isabelle, outside the default library [F, P]. So a conversion is not a
  change of names.
- **A task that was written for Lean can be above the chosen level.** The published example of
  VERINA gives the program a proof as an argument, and it uses an array. The chosen level and
  Isabelle have neither. The conversion to Isabelle needed four changes, and each one is a line
  of a gap report [R].
- **One text can have three meanings outside its domain.** An index outside a list gives a
  default value in Lean, a value that is not specified in Isabelle, and a value that the text
  must supply in Rocq [R]. A conversion can make a true statement false, or the reverse.
- **The sets of problems of route 3 are in Lean, nearly all of them.** VERINA, CLEVER, FVAPPS
  and miniCodeProps are in Lean 4. The one set in Lean, Isabelle and Rocq is VERINA inside
  ITPEval, and an agent made its versions [Q].
- **The strongest agents now prove nearly all of VERINA in Lean.** The best model had 3.6 % in
  the paper of VERINA (2025). Two agents of late 2026 report 188 and 189 of 189 [P]. The second
  agent also reports 597 of 600 conditions of NTP4VC and 669 of 672 problems of PutnamBench, in
  Lean [P]. So the rate of a top agent in Lean has no room left to show which proof assistant
  suits a problem. No source that was read runs such an agent in Isabelle or in Rocq on these
  sets.
- **Real code reaches route 3 through a front end that turns state and faults into values.**
  Aeneas does this for Rust, with Lean, Rocq, F* and HOL4 as targets and no Isabelle [P].
- **For the harness, route 3 is the best place to show a skeleton and a gap report, and at
  present the worst place to measure the choice.** Section 9 gives the reasons.

## 3. What route 3 is

### 3.1 The definition, with the first example

A problem of route 3 has two parts.

- **The program** is one function, or several. Each function is defined in the logic of the
  proof assistant, by equations. It takes values and it returns a value. It has no state, and
  it cannot fail.
- **The contract** is one statement about the program. For each input that meets a first
  condition (the precondition), the result meets a second condition (the postcondition).

In symbols the contract is `∀x. pre x → post x (f x)`. The statement contains the name `f`. A
proof assistant cannot hold the statement until it holds the definition of `f`. This property
makes route 3 a separate kind of problem. The usual name for a program that is written in this
way is a shallow embedding [M].

**Example E1, in Lean [R].** The program reverses a list with a second argument that collects
the result.

```lean
def itrev : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => itrev xs (x :: acc)

theorem itrev_eq_reverse (xs : List α) : itrev xs [] = xs.reverse := by
  simp [itrev_append]
```

The contract has no direct proof by induction on `xs`. The hypothesis of the induction speaks of
the accumulator `[]` only, and the recursive call has the accumulator `x :: acc`. The proof
needs a second statement first, which holds for each accumulator.

```lean
theorem itrev_append (xs acc : List α) : itrev xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [itrev, ih]
```

This second statement is a child of the contract, in the sense of the thesis. It is more general
than its parent. A proof of route 3 often has this form: an induction that follows the recursion
of the program, after a more general statement. TIP is a set of problems for provers that find
such statements [Q].

### 3.2 Route 3 against route 2

| | Route 2 | Route 3 |
|---|---|---|
| What the person writes | A program in a programming language, with a specification | The program as functions of the logic, and one statement |
| Who makes the statement | A tool, for example Why3 or Frama-C | The person |
| What the statement contains | Formulas only. The tool has replaced each step of the program by a formula | The name of the program. Its definition must come with the statement |
| Statements for one program | Many. NTP4VC has 600 conditions [Q] | One, or a few |
| The usual proof | A search by an automatic prover or a hammer. In NTP4VC Sledgehammer alone proves 18.00 % of the conditions, and no language model proves more than 11.46 % [Q] | An induction that follows the recursion of the program |
| What the proof assistant must have | The theories that the tool uses, for example integers, memory and sets | A command that accepts the definition, the types of the data, and the named concepts of the contract |
| Sets of problems | NTP4VC | VERINA, CLEVER, miniCodeProps, TIP (section 6) |

### 3.3 Route 3 against route 4

On route 4 a person first writes a model of a system. A program is then a piece of data, for
example a syntax tree, and a second definition gives the meaning of that data. The usual name is
a deep embedding [M]. On route 3 the program is a function itself, and the logic gives its
meaning. A statement of route 4 can speak about each program of a language. A statement of route
3 speaks about one program.

### 3.4 What the record of a problem of route 3 holds

On 13 December 2026 the owner chose the level of the universal representation. It is a statement
in a simply typed logic over a vocabulary of named concepts. This survey calls it the chosen
level. The record of E1 at this level has three parts.

```
record  itrev-reverse
  uses     list, nil, cons, append, reverse       (named concepts; each library answers for them)
  defines  itrev : list a -> list a -> list a
             itrev nil acc         = acc
             itrev (cons x xs) acc = itrev xs (cons x acc)
  goal     for each xs : list a,   itrev xs nil = reverse xs
```

The notation is for this survey only. The format of the record belongs to the third decision of
the owner. Two properties of such a record follow from the examples of section 4.

1. **The record carries a definition by recursion.** In a simply typed logic an equation of this
   kind is not yet a definition. A function with this equation must exist, and the usual reason
   is that the recursion ends. So each proof assistant must accept the equations with one of its
   commands, and the command can refuse (E3).
2. **The record cannot carry what is above the chosen level.** A proof as an argument of a
   program is one example. A type that depends on a value is a second example. A program that
   uses them must change before it enters the record (E4).

## 4. Six examples

The three files are in appendices A, B and C. Lean 4.36.0 accepts the Lean file and prints
nothing [R]. Isabelle2026 builds the session of the Isabelle theory [R]. Rocq 9.1.1 compiles
the Rocq file, and its report on each contract is "Closed under the global context", which
means that no proof uses an axiom [R]. A skeleton, in the owner's sense, has its proofs open.
The three files hold the proofs as well, so each statement is known to be true in the three
proof assistants.

| | The program | What the example shows | Lean 4.36.0 | Isabelle2026 | Rocq 9.1.1 |
|---|---|---|---|---|---|
| E1 | Reverse with an accumulator | A problem with no gap, and a child that is more general | Accepts [R] | Accepts [R] | Accepts [R] |
| E2 | Insertion sort | Two named concepts in three forms | Accepts [R] | Accepts, with an import from outside `Main` [R] | Accepts, with one of three predicates [R] |
| E3 | The number of decimal digits | A definition that one command cannot accept | Accepts [R] | Accepts [R] | `Fixpoint` rejects it. `Function` accepts it after a proof [R] |
| E4 | `removeElement` of VERINA | A task above the chosen level, and an index outside its domain | Accepts [R] | Accepts after four changes [R] | Accepts after the same changes [R] |
| E5 | An addition that can fail | The border with real code | Accepts [R] | Accepts [R] | Accepts [R] |
| E6 | A datatype that is not uniform | A type that Isabelle cannot state | Accepts a second form only [R] | Rejects [R] | Accepts [R] |

### 4.1 E1, reverse with an accumulator

Section 3.1 has the Lean text. The Isabelle text has the same lines [R].

```isabelle
fun itrev :: "'a list ⇒ 'a list ⇒ 'a list" where
  "itrev [] acc = acc"
| "itrev (x # xs) acc = itrev xs (x # acc)"

lemma itrev_append: "itrev xs acc = rev xs @ acc"
  by (induction xs arbitrary: acc) auto

theorem itrev_eq_rev: "itrev xs [] = rev xs"
  by (simp add: itrev_append)
```

In this survey a block of Isabelle shows the symbols as Isabelle displays them. The file of
appendix B has the names of the symbols, for example `\<Rightarrow>`.

**The gap report.** No gap in the three proof assistants [R]. Each of the five named concepts
has one constant in each library.

**What the libraries already hold.** Each library holds this program under another name. Lean
has `List.reverseAux`, with the lemma `reverseAux_eq : reverseAux as bs = reverse as ++ bs`,
which is the child of E1 [F]. Isabelle has `rev_conv_fold: rev xs = fold Cons xs []` [F]. Rocq
has `rev_append`, with the lemma `rev_append_rev : rev_append l l' = rev l ++ l'`, which is the
child again [R]. So a search of the library can answer for a program, and not only for a
concept of the contract.

### 4.2 E2, insertion sort

```
record  insertion-sort
  uses     nat, <=, list, nil, cons, sorted, permutation
  defines  ins : nat -> list nat -> list nat
             ins a nil        = cons a nil
             ins a (cons b l) = if a <= b then cons a (cons b l) else cons b (ins a l)
           isort : list nat -> list nat
             isort nil        = nil
             isort (cons a l) = ins a (isort l)
  goal     for each l : list nat,   sorted (isort l)  and  permutation (isort l) l
```

The contract in the three proof assistants:

```lean
theorem isort_spec (l : List Nat) :
    (isort l).Pairwise (· ≤ ·) ∧ (isort l).Perm l
```

```isabelle
theorem isort_spec: "sorted (isort l) ∧ mset (isort l) = mset l"
```

```coq
Theorem isort_spec (l : list nat) :
  StronglySorted le (isort l) /\ Permutation (isort l) l.
```

The record names "sorted" and "permutation", and it does not define them. Each library answers
in its own form.

| | Lean 4.36.0, core [F] | Isabelle2026 [F] | Rocq 9.0, standard library [P] |
|---|---|---|---|
| Sorted | `List.Pairwise (· ≤ ·)`, an inductive predicate. The head is related to each element of the tail | `sorted`, an abbreviation of `sorted_wrt (≤)`. `sorted_wrt` is a recursive function with the same content | Three inductive predicates. `LocallySorted` and `Sorted` relate each element to the next one. `StronglySorted` relates it to each later one |
| Permutation | `List.Perm`, an inductive relation with the rules `nil`, `cons`, `swap` and `trans` | `mset xs = mset ys`, the equality of two multisets. `mset` is in `HOL-Library`, outside `Main`. `perm` is an abbreviation of this equality | `Permutation`, an inductive relation with the rules `perm_nil`, `perm_skip`, `perm_swap` and `perm_trans` |
| The contract of the library's own sort | `mergeSort_perm : mergeSort l le ~ l`, and `pairwise_mergeSort` with two conditions on `le` | `mset_insort: mset (insort xs) = mset xs`, and `sorted_insort: sorted (insort xs)` | `Permuted_sort : forall l, Permutation l (sort l)`, and `StronglySorted_sort : forall l, Transitive leb -> StronglySorted leb (sort l)` |
| How the order on the elements arrives | An argument `le : α → α → Bool` | The type class `linorder` | A module with a Boolean order, `Orders.TotalLeBool'` |

The documentation of Rocq says of its two notions of "sorted": "The two notions are equivalent if
the order is transitive." Of its sort it says: "Transitivity is not mandatory, but without it
one can only prove LocallySorted and not StronglySorted." [P]

**The gap report.** No concept is absent. Each one is present in another form.

- Isabelle needs an import from outside its default library for "permutation". Its form is an
  equality, and the form of Lean and of Rocq is an inductive relation.
- Rocq has three predicates for "sorted". The conversion must choose one, and the choice
  changes the proof. Two of them agree with the third under a condition only.
- The examples use natural numbers. A record that is general in the order must also say how
  each proof assistant gets the order, and the three have three mechanisms.

**What the example shows.** The equality of two forms of one concept is a theorem, and
sometimes a theorem with a condition. So the gap report needs a value between "found" and
"absent". That value is "found in another form", with the theorem that joins the two forms.

The three proof assistants prove the contract [R]. In the Lean file and in the Isabelle theory
each proof is an induction with one call of automation after it. In the Rocq file the writer
wrote each step by hand, so its proofs are longer. This is no measure of Rocq.

### 4.3 E3, the number of decimal digits

```
record  digits-bound
  uses     nat, <, +, div, power, the numerals 1 and 10
  defines  digits : nat -> nat
             digits n = if n < 10 then 1 else 1 + digits (n div 10)
  goal     for each n : nat,   n < 10 ^ digits n
```

The recursive call is on `n div 10`. This is not a part of `n` as a piece of data, so the
recursion is not structural.

**Lean [R].** Lean accepts the definition with no added line. It finds a proof that `n / 10 < n`
when `n < 10` is false. It also derives an induction rule from the definition, and the proof of
the contract uses that rule.

```lean
def digits (n : Nat) : Nat :=
  if n < 10 then 1 else 1 + digits (n / 10)

theorem lt_pow_digits (n : Nat) : n < 10 ^ digits n := by
  fun_induction digits n with
  | case1 n h => omega
  | case2 n h ih =>
    rw [Nat.pow_add]
    generalize 10 ^ digits (n / 10) = p at ih ⊢
    omega
```

**Isabelle [R].** The command `fun` accepts the definition. Its message is `Found termination
order: "size <*mlex*> {}"`. It derives the rule `digits.induct`, which is
`(⋀n. (¬ n < 10 ⟹ ?P (n div 10)) ⟹ ?P n) ⟹ ?P ?a0.0`.

```isabelle
fun digits :: "nat ⇒ nat" where
  "digits n = (if n < 10 then 1 else 1 + digits (n div 10))"

theorem lt_pow_digits: "n < 10 ^ digits n"
proof (induction n rule: digits.induct)
```

**Rocq [R].** `Fixpoint` rejects the definition. Its message has these lines.

```
Recursive definition of digits is ill-formed.
Recursive call to digits has principal argument equal to
"n / 10" instead of a subterm of "n".
```

The reference manual gives the rule [P]: "To be accepted, a Fixpoint definition has to satisfy
syntactical constraints on a special argument", which it names "the decreasing argument". It
also says: "Fixpoint without the program attribute does not support the wf or measure clauses
of fixannot."

Rocq accepts the same equation through the command `Function` with a measure. It asks for a
proof that the measure becomes smaller at the recursive call. It then gives the equation
`digits_equation` and the induction rule `digits_ind`, and the proof of the contract uses that
rule [R].

```coq
Fail Fixpoint digits (n : nat) : nat :=
  if n <? 10 then 1 else 1 + digits (n / 10).

Function digits (n : nat) {measure (fun m => m) n} : nat :=
  if lt_dec n 10 then 1 else 1 + digits (n / 10).
Proof.
  intros n Hge _. apply Nat.div_lt; lia.
Defined.

Theorem lt_pow_digits (n : nat) : n < 10 ^ digits n.
Proof.
  functional induction (digits n).
```

A second form is the attribute `Program` with a measure. The manual describes it: "measure f R
where f is a value of type X computed on any subset of the arguments", and "X defaults to nat
and R to lt" [P]. Rocq accepts the definition in this form after the same proof, and it gives
no equation for it [R]. A third way is the plug-in Equations [M].

The standard library of Rocq shows the same limit. Its merge of two sorted lists has an inner
function, `let fix merge_aux l2 := ...`, so that each of the two recursions is structural [P].
NTP4VC met the limit as well, and it added an axiom where the check of termination failed [Q,
read as a summary only].

**The gap report.** Lean and Isabelle have no gap. Rocq has a gap of a new class. No concept is
absent. A proof is absent, which is the proof that `n div 10 < n` when `n < 10` is false. This
proof is a small statement at the chosen level. In the Rocq file it is one line, `apply
Nat.div_lt; lia` [R].

**A proposal of the writer, which the owner has not decided.** The record of a recursive
function that is not structural carries a measure, and it carries the statement that the measure
becomes smaller at each call. Each proof assistant then uses its own command, and the statement
is a child that a prover can prove.

### 4.4 E4, the task `removeElement` of VERINA

The three definitions and the statement are from Figure 1 of the paper of VERINA, as a reader
reported them [P]. The paper leaves the proof open. The proof in appendix A is new [R].

```lean
def removeElement_pre (s : Array Int) (k : Nat) : Prop :=
  k < s.size -- the index must be smaller than the array size

def removeElement (s : Array Int) (k : Nat) (h_precond : removeElement_pre s k) : Array Int :=
  s.eraseIdx! k

def removeElement_post (s : Array Int) (k : Nat) (res: Array Int) (h_precond : removeElement_pre s k)
  : Prop :=
  res.size = s.size - 1 ∧ -- Only one element is removed
  (∀ i, i < k → res[i]! = s[i]!) ∧ -- The elements before index k remain unchanged
  (∀ i, i < res.size → i ≥ k → res[i]! = s[i + 1]!)

theorem removeElement_spec (s: Array Int) (k: Nat) (h_precond : removeElement_pre s k) :
    removeElement_post s k (removeElement s k h_precond) h_precond
```

The Isabelle text after the conversion [R]:

```isabelle
definition remove_element_pre :: "int list ⇒ nat ⇒ bool" where
  "remove_element_pre s k ⟷ k < length s"

definition remove_element :: "int list ⇒ nat ⇒ int list" where
  "remove_element s k = take k s @ drop (Suc k) s"

definition remove_element_post :: "int list ⇒ nat ⇒ int list ⇒ bool" where
  "remove_element_post s k res ⟷
     length res = length s - 1 ∧
     (∀i. i < k ⟶ res ! i = s ! i) ∧
     (∀i. i < length res ⟶ i ≥ k ⟶ res ! i = s ! (i + 1))"

theorem remove_element_spec:
  assumes "remove_element_pre s k"
  shows "remove_element_post s k (remove_element s k)"
  using assms
  unfolding remove_element_pre_def remove_element_def remove_element_post_def
  by (auto simp: nth_append min_def)
```

The Rocq text has the same four changes, and Rocq accepts it with its proof [R]. Its index is
`nth i res 0%Z`. The third argument is the value outside the list, and the conversion must
choose it.

**The gap report for Isabelle.**

| Item of the Lean task | In Isabelle2026 | Class of the gap | What closes it |
|---|---|---|---|
| The type `Array Int` | `Main` has no type of arrays. `HOL-Library` has `iarray`, a datatype with one constructor over a list [F] | A type | A change of representation. The conversion uses `int list` |
| The function `eraseIdx!` | `List.thy` has no function that removes the element at an index [F] | A named concept that is absent | A definition by the conversion, from `take` and `drop` |
| The argument `h_precond`, a proof | HOL has no proof as an argument of a function [M] | Above the chosen level | The argument is dropped. The precondition becomes an assumption of the theorem |
| The index `res[i]!` | `res ! i` | The meaning outside the domain | Nothing here. Each index of the statement is inside the list |

The third row is lost at the record, before any proof assistant. In this task the loss does no
harm, because the program does not use the proof. Lean itself says so. Its linter reports that
`h_precond` "is not explicitly referenced" in `removeElement` [R].

**One text, three meanings.**

| The text | Lean 4.36.0 | Isabelle2026 | Rocq 9.1.1 |
|---|---|---|---|
| An index outside a list | The default value of the type. `([] : List Nat)[0]! = 0` holds by computation [R] | Not specified. The definition of `!` has no equation for the empty list [F]. `[] ! 0 = 0` has no proof, and Nitpick finds a model in which it is false [R] | The text must supply the value. `nth` has a third argument for it, and `nth 0 [] 7 = 7` holds by computation [R] |
| `7 - 9` on natural numbers | `0` [R] | `0` [R] | `0` [R] |
| `7 / 0` on natural numbers | `0` [R] | `0` [R] | `0` [R] |
| A recursive function with no proof that it ends | `partial def` accepts it, and then no equation exists for a proof. `unfold` fails [R] | `function` accepts it, and its equations hold on a domain only [M] | `Fixpoint` cannot accept it [R] |

In E4 each index is inside the list when the precondition holds. The Lean proof shows this,
because it replaces each `!` by the checked index [R]. So the Lean statement and the Isabelle
statement say the same. For a statement with an index outside the list, they do not. `∀ i,
res[i]! = 0` for the empty array is true in Lean and has no proof in Isabelle.

### 4.5 E5, an addition that can fail

```lean
def addU8 (a b : Nat) : Option Nat :=
  if a + b < 256 then some (a + b) else none

theorem addU8_spec (a b r : Nat) (h : addU8 a b = some r) : r = a + b ∧ r < 256
```

A function of route 3 cannot fail. Real code can. A front end keeps the fault as a value, here
`none`, and the contract speaks about that value. The example is an illustration by the writer.
It is not the output of a tool. The three proof assistants accept it [R]. Section 8 names the
tools that do this for real code.

### 4.6 E6, a datatype that is not uniform

In the recursive occurrence the argument of the type changes from `a` to `a × a`.

- **Isabelle2026 rejects it [R].** The command is `datatype 'a nest = NNil | NCons 'a "('a × 'a)
  nest"`. The message is `Wrong type arguments in recursive type "('a × 'a) nest" (expected "'a
  nest")`.
- **Lean 4.36.0 rejects the form with a parameter and accepts a second form [R].** For
  `inductive Nest (α : Type)` the message is "Mismatched inductive type parameter in Nest (α ×
  α)". Lean accepts `inductive Nest : Type → Type 1`, in which the argument is an index and the
  type is one universe higher. A recursive function on it computes.
- **Rocq 9.1.1 accepts the form with a parameter [R].** It also derives the induction rule
  `nest_ind`. The reference manual has the same shape as an example, `Inductive list2 (A:Set) :
  Set := | nil2 : list2 A | cons2 : A -> list2 (A*A) -> list2 A.`, and it shows the answer
  "list2 is defined" [P].

NTP4VC met this limit. Its conditions with such datatypes were left out for Isabelle [Q, read as
a summary only].

**The gap report.** For Isabelle the entry is "a type that the proof assistant cannot state in
this form". The harness must then choose between another encoding and the answer "cannot
state". ITPEval took the second way for ACL2: "unrepresentable statements excluded rather than
approximated" [Q].

## 5. Where the three proof assistants differ on route 3

| Dimension | Lean 4.36.0 | Isabelle2026 | Rocq 9.1.1 |
|---|---|---|---|
| Recursion | Structural recursion, and recursion on a measure. Lean looks for the proof that the measure becomes smaller [R] | `fun` looks for a termination order [R]. `function` takes a proof by hand [M] | `Fixpoint` is structural only [R]. `Function` and `Program Fixpoint` take a measure and ask for the proof [R] |
| A function with no proof that it ends | `partial def`, with no equation for a proof [R] | `function`, with equations on a domain only [M] | Not accepted [R] |
| An induction rule from a definition | `digits.induct`, used by `fun_induction` [R] | `digits.induct` [R] | `digits_ind`, from `Function` [R] |
| Datatypes that are not uniform | As a family with an index [R] | Not accepted [R] | Accepted [R] |
| A proof as an argument, a type that depends on a value | Yes [R] | No [M] | Yes [R] |
| An index outside a list | The default value [R] | Not specified [R, F] | A value that the text supplies [R] |
| "Sorted" and "permutation" | One form of each, in the core library [F] | One form of each, the second outside `Main` [F] | Three forms and one form [P] |
| Automation after an induction | `simp`, `omega`, `grind` [R] | `auto`, `simp`, and Sledgehammer [R for the first two] | `lia` [R]. A hammer is a plug-in [M] |
| A search for a counterexample | A separate package [M] | Nitpick, a part of the distribution [R] | A plug-in [M] |
| Running the program | By computation in the kernel, `rfl` [R] | The code generator [M] | By computation, `reflexivity` [R]. Extraction [M] |

**Reading.**

- The chosen level is the logic of Isabelle/HOL. The examples show that the logic is one
  dimension among several. Isabelle holds each statement of the six examples, and its command
  for datatypes is the narrowest of the three.
- Each proof assistant is the narrow one on some row. So "which proof assistant suits this
  problem" has a part that needs no prover. The conversion alone finds it, and the gap report
  states it.
- A row with [M] is a place to check before the proposal cites it.

## 6. The sets of problems on route 3

| Set | Size | Language | How it was made | Tag |
|---|---|---|---|---|
| TIP (2015) | 340 problems in 2015 | Its own format. A tool converts to WhyML, to SMT-LIB, to Isabelle and to Haskell | Problems for provers that do induction. They are small | [Q] |
| miniCodeProps (2024) | 201 specifications | Lean 4 | A translation by hand of Haskell programs of TIP. Three groups: "medley", termination, sorting | [P] |
| FVAPPS (2025) | 4,715 samples, 1,083 of them curated | Lean 4 | Not read | [S] |
| CLEVER (2025) | 161 of the 164 problems of HumanEval | Lean 4 | "not all problems could be formalized due to limitations in Lean 4 and its supported libraries" | [S] |
| VERINA (2025) | 189 programs, each with a description, code, a specification, a proof and tests | Lean 4 | 49 by hand from a set in Dafny, 59 by a model from CloverBench and then corrected, 81 from the submissions of students | [P] |
| AlgoVeri (2026) | 77 tasks | Dafny, Verus and Lean | Only the Lean part is route 3. Dafny and Verus send conditions to an automatic prover, which is route 2 | [Q, M] |
| VeriBench | Not known | Lean 4, from Python | The paper is a PDF that no reader could open | [S] |
| Aegis, the generator of EasyProver (2026) | 2,045 pairs of a Rust program and a Lean program, and 11,533 candidate specifications | Lean 4, through Aeneas | An agent writes Rust for LeetCode problems, and Aeneas converts it | [P] |
| VERINA inside ITPEval, version 2 (2026) | 189 statements | Ten proof assistants | An agent made the versions. Persons reviewed 390 items of the whole set | [Q] |

**Two collections that persons wrote, one for each of two proof assistants.** The distribution of
Isabelle2026 has the folder `HOL/Data_Structures`, with about fifty theories on sorting, search
trees, heaps and tries [F]. They belong to a textbook by Nipkow and others [M]. For Rocq, the
third volume of Software Foundations, "Verified Functional Algorithms", covers the same subjects
[M]. The two collections are not aligned problem by problem. They state the same textbook
contracts in the forms of section 4.2, and no model made them.

**Reading.** No set of route 3 exists that its own authors wrote in Lean, in Isabelle and in
Rocq. For routes 1 and 2 such sets exist (PutnamBench, NTP4VC) [Q].

## 7. What provers reach

**VERINA, proofs only.** Each row is a report of the authors of the source. The conditions
differ from row to row.

| Prover | Rate of proofs | Conditions | Source |
|---|---|---|---|
| o4-mini | 3.6 % | "one trial per task" | VERINA [P] |
| Goedel-Prover-V2-32B | 11.2 % | One attempt | VERINA [P] |
| o4-mini with repair | 20.1 % | "64 refinement steps", with the messages of Lean | VERINA [P] |
| General models and neural provers | "at most 24.3%" | As two later studies measured them | Eureka [P] |
| Goedel-Code-Prover | "68.8% and 62.3% with implementations supplied" | Trained for the task | Eureka [P] |
| Eureka | 188 of 189, which is 99.5 % [A] | An agent | Eureka [P] |
| EasyProver | 189 of 189 | An agent, "by proof or refutation" | EasyProver [P] |

In the paper of VERINA the best model writes correct code for 61.4 % of the tasks and a
correct specification for 51.0 %. So in 2025 the proof was the hard part of route 3.

**miniCodeProps [P].** GPT-4o with 32 attempts proves 75.6 % of the easy group (65 of 86), and
4.34 % of the two other groups (5 of 115). The authors on the cause: "more complicated recursive
calls require the user to explicitly prove termination". They also write: "Some of these lemmas
took hours of human effort to prove."

**CLEVER [S].** In its first version one problem of 161 was solved from end to end.

**EasyProver on three kinds of problem, in Lean [P].** The paper reports 669 of 672 problems of
PutnamBench, 597 of 600 conditions of NTP4VC, and all 189 tasks of VERINA. On its own set of
generated specifications for Rust code it proves 1,054 of 2,000 (52.7 %) "within a 30-minute
budget per statement".

**Reading.**

1. **The rate of a top agent in Lean is at its ceiling on three kinds of problem.** In January
   2026 the best rate in Lean in the paper of NTP4VC was 3.00 % [Q]. In October 2026 an agent
   reports 597 of 600.
2. **So this rate cannot show which proof assistant suits a problem.** A difference can appear
   in three places only. They are the cost of a proof (time, tokens, attempts), the rate of a
   prover of middle strength, and the problems on which the conversion leaves a gap.
3. **No source that was read runs such an agent in Isabelle or in Rocq on these sets.** This is
   the open measurement.
4. **Some statements of a set are false.** EasyProver counts refutations, and Eureka reports
   that "One VERINA statement omits a precondition its theorem needs". A conversion can also
   make a statement false (section 4.4). So a skeleton needs a search for a counterexample
   before a prover gets it.
5. **Generated specifications for converted Rust code stay hard.** The rate there is 52.7 %.

## 8. From real code to route 3

- **Aeneas [P].** It converts safe Rust to pure functions. Its page says: "We currently support
  F*, Coq, HOL4 and Lean." and "Our most mature backends are Lean and HOL4." It has no back end
  for Isabelle. A reader reported these properties of its output. An operation that can
  overflow, leave the bounds of an array or divide by zero returns a result that can be a fault,
  and such operations "are sequenced monadically". A machine integer has "a mathematical
  projection `.val`". A loop becomes a function, and a change through a reference becomes a
  second function that builds the new value. Unsafe Rust and concurrency are outside it.
- **AutoCorrode [P].** Its page says: "AutoCorrode provides infrastructure for reasoning about
  imperative programs in Isabelle/HOL." It has a language near Rust, µRust, which a person
  writes inside Isabelle. The program is a term of the logic in a monad that carries the state
  and the faults, and the proofs use a calculus of weakest preconditions and tactics for
  separation logic. The page names no tool that reads real Rust. This is the setting of the
  owner's honours project.
- **AutoCorres [M].** It converts C to functions in a monad in Isabelle.
- **hs-to-coq [M].** It converts Haskell to functions of Rocq.
- **Creusot [M].** It sends Rust with contracts to Why3, and Why3 makes conditions. This is
  route 2, not route 3.

**Rust on three ways.** One Rust function can become a set of conditions (Creusot, route 2), a
pure function with faults as values (Aeneas, route 3), or a program in a monad that a person
writes again (µRust, between route 3 and route 4). The proof assistants that each way reaches
are different. Route 2 reaches Lean, Isabelle and Rocq through Why3 [Q]. Aeneas does not reach
Isabelle.

## 9. What this means for the universal harness

This section is the reading of the writer. The owner has decided nothing here.

### 9.1 The gap report on route 3 has five classes

| Class | Example | What closes the gap |
|---|---|---|
| A definition that a command cannot accept | E3 in Rocq | A proof, which is a child statement |
| A type that the proof assistant cannot state | E6 in Isabelle; the array of E4 | Another encoding, or "cannot state" |
| A feature above the chosen level | The proof argument of E4 | It is dropped at the record, and the record says so |
| A named concept | E4, absent. E2, outside the default library. E2, in another form | A definition, an import, or a theorem that joins two forms |
| The meaning outside the domain | The index of E4 | A check that each use is inside the domain, or a mark on the statement |

Each route fills another part of the report. On route 1 the gaps are concepts of mathematics in
the library. On route 2 they are the theories of the tool. On route 3 they are the commands for
definitions and the types of data.

### 9.2 What the record of route 3 needs beyond a statement

1. The equations of each function of the program.
2. For a recursion that is not structural, a measure and the statement that it becomes smaller
   (the proposal of section 4.3).
3. For each operation that has a domain, a mark that says whether each use is inside the domain.
4. A list of what the front end dropped or changed to reach the chosen level.

### 9.3 The second decision

The view of step 75 stands, with a better reason.

- **Route 3 shows the skeleton and the gap report best.** The gaps are small, a proof assistant
  can check each one in seconds, and five classes appear in six programs.
- **Route 3 is at present the worst route for a measure of the choice.** Its sets are in Lean.
  The one set in three proof assistants was made by an agent. The rate of a top agent in Lean is
  at its ceiling.
- **So the recommendation is unchanged.** The first version takes routes 1 and 2, for which
  authors wrote the same problems in Lean, Isabelle and Rocq. Route 3 serves two purposes. It is
  the worked example of the proposal to the supervisor. It is also the kind that the harness has
  not seen, for the test.
- **A test on route 3 needs no aligned set.** The harness takes a task of VERINA in Lean,
  makes the record, and makes the skeleton in Isabelle and in Rocq. Each proof assistant checks
  its skeleton. The versions of ITPEval are a second opinion on the same tasks.

### 9.4 The measurement

- A rate at the ceiling carries no information (section 7). The test must report the cost, or
  use a prover of middle strength.
- The model for which the owner has a key is of middle strength on these sets. In the paper of
  NTP4VC, DeepSeek-V3.1 proves 1.67 % of the conditions in Lean, 3.17 % in Rocq and 6.25 % in
  Isabelle with eight attempts [Q]. Each run costs money and needs the owner's decision.
- A part of the answer needs no prover and no money. The conversion and the check by each proof
  assistant give the gap report.

### 9.5 What is new, as far as this survey went

- No source runs a prover on the same problems of route 3 in Lean, Isabelle and Rocq. ITPEval
  converts the statements of VERINA and runs no prover across proof assistants [Q].
- No source reports, for a task of route 3, the list of what the target proof assistant lacks.

## 10. Sources, and what was not read

**Papers that a reader opened [P].**

- VERINA: Ye, Yan, He, Kasriel, Yang, Song, "VERINA: Benchmarking Verifiable Code Generation",
  arXiv:2505.23135, version 2 of 18 October 2025.
- Eureka: Ganguly and others, arXiv:2611.41292, 30 November 2026.
- EasyProver: Ganguly, Raghunathan, Jovanović, Singh, Kong, Tomb, Goel, Erata, Bayless,
  arXiv:2610.38174, version 1 of 28 October 2026.
- miniCodeProps: Lohn and Welleck, arXiv:2406.11915, version 2 of 10 October 2024. The two
  tables of the paper give different sizes for the groups (110, 28 and 63 in one; 86 and 115 in
  the other).

**Pages that a reader opened [P].**

- Aeneas, https://github.com/AeneasVerif/aeneas. The reader also took some properties of the
  output of Aeneas from the paper of EasyProver.
- AutoCorrode, https://github.com/awslabs/AutoCorrode.
- The documentation of Rocq 9.0, under https://rocq-prover.org/doc/V9.0.0/. Six pages:
  `stdlib/Stdlib.Sorting.Sorted.html`, `stdlib/Stdlib.Sorting.Permutation.html`,
  `stdlib/Stdlib.Sorting.Mergesort.html`, `stdlib/Stdlib.Lists.List.html`,
  `refman/language/core/inductive.html` and `refman/addendum/program.html`. On the page of
  lists the reader did not find the definitions of `nth`, `firstn`, `skipn` and `rev_append` in
  the part that it could quote. Rocq 9.1.1 printed `nth` and `rev_append` (appendix D).

**Files that the writer read [F].**

- Lean 4.36.0, under `src/lean/Init/Data/List/` of the toolchain. `Basic.lean` (`Perm`,
  `Pairwise`), `Lemmas.lean` (`reverseAux_eq`), `Sort/Basic.lean` and `Sort/Lemmas.lean`
  (`mergeSort`, `mergeSort_perm`, `pairwise_mergeSort`).
- Isabelle2026, under `src/HOL/`. `List.thy` (`nth`, `sorted_wrt`, `sorted`, `rev_conv_fold`),
  `Library/IArray.thy`, `Combinatorics/List_Permutation.thy` (`perm`),
  `Data_Structures/Sorting.thy` (`insort`, `mset_insort`, `sorted_insort`).

**By search summary only [S].** CLEVER (arXiv:2505.13938) and a later audit of it
(arXiv:2605.23772); FVAPPS (arXiv:2502.05714); VeriBench; AutoRocq (arXiv:2511.17330), an agent
for Rocq on C programs; RAIN (arXiv:2610.30759).

**Not read, and not checked.**

- VeriBench. The paper is a PDF, and no reader could open it.
- Each [M] item. The most important ones are the plug-ins of Rocq (Equations, a hammer, a
  search for a counterexample), the command `function` of Isabelle, and the statements on
  AutoCorres, hs-to-coq and Creusot.
- The numbers of the agent papers are reports of their authors. No one repeated them here.

## Appendix A. The Lean file

Checked with Lean 4.36.0 on 13 December 2026. The command is `lean Showcase.lean`, and the file
prints nothing.

```lean
/-
Route 3 showcase, Lean 4 (core library only, no Mathlib).

Route 3: the program is written as functions of the logic, and the statement
to prove is the contract of the program.

Checked with Lean 4.36.0 on 13 December 2026:  lean Showcase.lean
The file must print nothing.
-/

namespace Route3

/-! ## E1. Reverse with an accumulator

The program is `itrev`. The contract is `itrev xs [] = xs.reverse`.
The contract has no direct proof by induction. The proof needs a more general
statement about every accumulator. That statement is the child of the
decomposition. -/

def itrev : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => itrev xs (x :: acc)

/-- The child: the statement for every accumulator. -/
theorem itrev_append (xs acc : List α) : itrev xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [itrev, ih]

/-- The contract. -/
theorem itrev_eq_reverse (xs : List α) : itrev xs [] = xs.reverse := by
  simp [itrev_append]

/-! ## E2. Insertion sort

The contract has two named concepts: "sorted" and "is a permutation of".
Lean core holds them as `List.Pairwise (· ≤ ·)` and `List.Perm`. -/

def ins (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: l => if a ≤ b then a :: b :: l else b :: ins a l

def isort : List Nat → List Nat
  | [] => []
  | a :: l => ins a (isort l)

theorem ins_perm (a : Nat) (l : List Nat) : (ins a l).Perm (a :: l) := by
  induction l with
  | nil => simp [ins]
  | cons b l ih => grind [ins, List.Perm.swap, List.Perm.cons, List.Perm.trans]

theorem isort_perm (l : List Nat) : (isort l).Perm l := by
  induction l with
  | nil => simp [isort]
  | cons a l ih => exact (ins_perm a (isort l)).trans (List.Perm.cons a ih)

theorem mem_ins (a x : Nat) (l : List Nat) : x ∈ ins a l ↔ x = a ∨ x ∈ l := by
  induction l with
  | nil => simp [ins]
  | cons b l ih => grind [ins]

theorem ins_sorted (a : Nat) (l : List Nat) (h : l.Pairwise (· ≤ ·)) :
    (ins a l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [ins]
  | cons b l ih => grind [ins, mem_ins, List.pairwise_cons]

theorem isort_sorted (l : List Nat) : (isort l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [isort]
  | cons a l ih => exact ins_sorted a (isort l) ih

/-- The contract. -/
theorem isort_spec (l : List Nat) :
    (isort l).Pairwise (· ≤ ·) ∧ (isort l).Perm l :=
  ⟨isort_sorted l, isort_perm l⟩

/-! ## E3. The number of decimal digits

The recursive call is on `n / 10`. That is not a part of `n` as a piece of data,
so the recursion is not structural. Lean accepts the definition because it
finds a proof that `n / 10 < n` when `n < 10` is false. -/

def digits (n : Nat) : Nat :=
  if n < 10 then 1 else 1 + digits (n / 10)

/-- The contract: `n` has at most `digits n` decimal digits.
The proof uses the induction rule that Lean derives from the definition. -/
theorem lt_pow_digits (n : Nat) : n < 10 ^ digits n := by
  fun_induction digits n with
  | case1 n h => omega
  | case2 n h ih =>
    rw [Nat.pow_add]
    generalize 10 ^ digits (n / 10) = p at ih ⊢
    omega

/-! ## E4. The task `removeElement` of VERINA

The three definitions and the statement are from Figure 1 of the VERINA paper
(arXiv:2505.23135), as a reader reported them. The paper leaves the proof open
(`sorry`). The proof below is new. The program takes the proof of the
precondition as an argument (`h_precond`) and does not use it. The two lines
`set_option` stop the warning about that. -/

def removeElement_pre (s : Array Int) (k : Nat) : Prop :=
  k < s.size -- the index must be smaller than the array size

set_option linter.unusedVariables false in
def removeElement (s : Array Int) (k : Nat) (h_precond : removeElement_pre s k) : Array Int :=
  s.eraseIdx! k

set_option linter.unusedVariables false in
def removeElement_post (s : Array Int) (k : Nat) (res: Array Int) (h_precond : removeElement_pre s k)
  : Prop :=
  res.size = s.size - 1 ∧ -- Only one element is removed
  (∀ i, i < k → res[i]! = s[i]!) ∧ -- The elements before index k remain unchanged
  (∀ i, i < res.size → i ≥ k → res[i]! = s[i + 1]!)

theorem removeElement_spec (s: Array Int) (k: Nat) (h_precond : removeElement_pre s k) :
    removeElement_post s k (removeElement s k h_precond) h_precond := by
  have hk : k < s.size := h_precond
  have he : s.eraseIdx! k = s.eraseIdx k hk := by
    simp [Array.eraseIdx!, hk]
  unfold removeElement removeElement_post
  rw [he]
  have hsize : (s.eraseIdx k hk).size = s.size - 1 := Array.size_eraseIdx k hk
  refine ⟨hsize, ?_, ?_⟩
  · intro i hi
    have h1 : i < (s.eraseIdx k hk).size := by omega
    have h2 : i < s.size := by omega
    rw [getElem!_pos _ i h1, getElem!_pos s i h2, Array.getElem_eraseIdx]
    simp [hi]
  · intro i hi hik
    have h2 : i + 1 < s.size := by omega
    have h3 : ¬ i < k := by omega
    rw [getElem!_pos _ i hi, getElem!_pos s (i + 1) h2, Array.getElem_eraseIdx]
    simp [h3]

/-! ## E5. A failure as a value

A program of route 3 has no state and no fault. A front end for real code keeps
both as values. Here the addition of two 8-bit numbers returns `none` when the
sum does not fit. This is an illustration of the form. It is not the output of
a tool. -/

def addU8 (a b : Nat) : Option Nat :=
  if a + b < 256 then some (a + b) else none

theorem addU8_spec (a b r : Nat) (h : addU8 a b = some r) : r = a + b ∧ r < 256 := by
  unfold addU8 at h
  split at h
  · injection h with h
    omega
  · cases h

/-! ## E6. A datatype that is not uniform

In the recursive occurrence the argument of the type changes from `α` to
`α × α`. Lean rejects the form with a parameter, `inductive Nest (α : Type)`.
It accepts the form below, in which the argument is an index and the type lives
one universe higher. -/

inductive Nest : Type → Type 1 where
  | nil {α : Type} : Nest α
  | cons {α : Type} : α → Nest (α × α) → Nest α

def Nest.size : {α : Type} → Nest α → Nat
  | _, .nil => 0
  | _, .cons _ rest => 1 + rest.size

example : (Nest.cons (1 : Nat) (Nest.cons (2, 3) Nest.nil)).size = 2 := rfl

/-! ## What one text means outside its domain

Each line below is true in Lean by computation. -/

example : ([] : List Nat)[0]! = 0 := rfl      -- an index outside the list gives the default value
example : (#[] : Array Int)[3]! = 0 := rfl    -- the same for an array
example : (7 : Nat) - 9 = 0 := rfl            -- subtraction of natural numbers stops at zero
example : (7 : Nat) / 0 = 0 := rfl            -- division by zero gives zero

end Route3
```

## Appendix B. The Isabelle theory

Checked with Isabelle2026 on 13 December 2026. The command is `isabelle build -D .` in a folder
that holds the theory and the file `ROOT` below.

```
session Route3 = HOL +
  sessions
    "HOL-Library"
  theories
    Showcase
```

```isabelle
(*
  Route 3 showcase, Isabelle/HOL.

  Route 3: the program is written as functions of the logic, and the statement
  to prove is the contract of the program.

  Checked with Isabelle2026 on 13 December 2026:  isabelle build -D .
*)

theory Showcase
  imports Main "HOL-Library.Multiset"
begin

section \<open>E1. Reverse with an accumulator\<close>

fun itrev :: "'a list \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "itrev [] acc = acc"
| "itrev (x # xs) acc = itrev xs (x # acc)"

text \<open>The child: the statement for every accumulator.\<close>

lemma itrev_append: "itrev xs acc = rev xs @ acc"
  by (induction xs arbitrary: acc) auto

text \<open>The contract.\<close>

theorem itrev_eq_rev: "itrev xs [] = rev xs"
  by (simp add: itrev_append)


section \<open>E2. Insertion sort\<close>

text \<open>
  The contract has two named concepts: "sorted" and "is a permutation of".
  The theory Main holds \<open>sorted\<close>. It holds no permutation of lists. The usual
  form is the equality of two multisets, and \<open>mset\<close> is in HOL-Library.
\<close>

fun ins :: "nat \<Rightarrow> nat list \<Rightarrow> nat list" where
  "ins a [] = [a]"
| "ins a (b # l) = (if a \<le> b then a # b # l else b # ins a l)"

fun isort :: "nat list \<Rightarrow> nat list" where
  "isort [] = []"
| "isort (a # l) = ins a (isort l)"

lemma mset_ins: "mset (ins a l) = add_mset a (mset l)"
  by (induction l) auto

lemma mset_isort: "mset (isort l) = mset l"
  by (induction l) (auto simp: mset_ins)

lemma set_ins: "set (ins a l) = insert a (set l)"
  by (induction l) auto

lemma sorted_ins: "sorted l \<Longrightarrow> sorted (ins a l)"
  by (induction l) (auto simp: set_ins)

lemma sorted_isort: "sorted (isort l)"
  by (induction l) (auto simp: sorted_ins)

text \<open>The contract.\<close>

theorem isort_spec: "sorted (isort l) \<and> mset (isort l) = mset l"
  by (simp add: sorted_isort mset_isort)


section \<open>E3. The number of decimal digits\<close>

text \<open>
  The recursive call is on \<open>n div 10\<close>, so the recursion is not structural.
  The command \<open>fun\<close> accepts the definition because it finds a termination order.
\<close>

fun digits :: "nat \<Rightarrow> nat" where
  "digits n = (if n < 10 then 1 else 1 + digits (n div 10))"

declare digits.simps [simp del]

text \<open>The contract: \<open>n\<close> has at most \<open>digits n\<close> decimal digits.\<close>

theorem lt_pow_digits: "n < 10 ^ digits n"
proof (induction n rule: digits.induct)
  case (1 n)
  show ?case
  proof (cases "n < 10")
    case True
    then show ?thesis
      by (subst digits.simps) simp
  next
    case False
    then have "n div 10 < 10 ^ digits (n div 10)"
      using "1.IH" by simp
    then have "n < 10 * 10 ^ digits (n div 10)"
      by arith
    then show ?thesis
      using False by (subst digits.simps) simp
  qed
qed


section \<open>E4. The task removeElement of VERINA, with a list in the place of the array\<close>

text \<open>
  The theory Main has no type of arrays and no function that removes the element
  at an index. The conversion uses a list, and it defines the function.
\<close>

definition remove_element_pre :: "int list \<Rightarrow> nat \<Rightarrow> bool" where
  "remove_element_pre s k \<longleftrightarrow> k < length s"

definition remove_element :: "int list \<Rightarrow> nat \<Rightarrow> int list" where
  "remove_element s k = take k s @ drop (Suc k) s"

definition remove_element_post :: "int list \<Rightarrow> nat \<Rightarrow> int list \<Rightarrow> bool" where
  "remove_element_post s k res \<longleftrightarrow>
     length res = length s - 1 \<and>
     (\<forall>i. i < k \<longrightarrow> res ! i = s ! i) \<and>
     (\<forall>i. i < length res \<longrightarrow> i \<ge> k \<longrightarrow> res ! i = s ! (i + 1))"

theorem remove_element_spec:
  assumes "remove_element_pre s k"
  shows "remove_element_post s k (remove_element s k)"
  using assms
  unfolding remove_element_pre_def remove_element_def remove_element_post_def
  by (auto simp: nth_append min_def)


section \<open>E5. A failure as a value\<close>

definition add_u8 :: "nat \<Rightarrow> nat \<Rightarrow> nat option" where
  "add_u8 a b = (if a + b < 256 then Some (a + b) else None)"

theorem add_u8_spec:
  assumes "add_u8 a b = Some r"
  shows "r = a + b \<and> r < 256"
  using assms unfolding add_u8_def by (auto split: if_splits)


section \<open>What one text means outside its domain\<close>

lemma "(7::nat) - 9 = 0" by simp
lemma "(7::nat) div 0 = 0" by simp

text \<open>
  The value of an index outside the list is not specified. Nitpick finds a model
  in which the statement is false, so the statement has no proof. The build fails
  if Nitpick does not find that model.
\<close>

lemma "([] :: nat list) ! 0 = 0"
  nitpick [expect = genuine]
  oops

end
```

## Appendix C. The Rocq file

Checked with Rocq 9.1.1 on 13 December 2026, in a container of the image
`rocq/rocq-prover:9.1`. The command is `rocq compile Showcase.v`, and the file prints
nothing.

```coq
(*
  Route 3 showcase, Rocq.

  Route 3: the program is written as functions of the logic, and the statement
  to prove is the contract of the program.

  Checked with Rocq 9.1.1 (the image rocq/rocq-prover:9.1) on 13 December 2026:
    rocq compile Showcase.v
*)

From Stdlib Require Import List Arith ZArith Lia Sorted Permutation Program Recdef.
Import ListNotations.

(* ---------------------------------------------------------------------- *)
(* E1. Reverse with an accumulator                                         *)
(* ---------------------------------------------------------------------- *)

Fixpoint itrev {A : Type} (xs acc : list A) : list A :=
  match xs with
  | [] => acc
  | x :: xs' => itrev xs' (x :: acc)
  end.

(* The child: the statement for every accumulator. *)
Lemma itrev_append {A : Type} (xs acc : list A) :
  itrev xs acc = rev xs ++ acc.
Proof.
  revert acc.
  induction xs as [| x xs IH]; intros acc; simpl.
  - reflexivity.
  - rewrite IH. rewrite <- app_assoc. reflexivity.
Qed.

(* The contract. *)
Theorem itrev_eq_rev {A : Type} (xs : list A) : itrev xs [] = rev xs.
Proof.
  rewrite itrev_append. apply app_nil_r.
Qed.

(* ---------------------------------------------------------------------- *)
(* E2. Insertion sort                                                      *)
(* ---------------------------------------------------------------------- *)

(* The standard library holds three predicates for "sorted" (LocallySorted,
   Sorted, StronglySorted) and the relation Permutation. The skeleton uses
   StronglySorted, which has the same form as the predicates of Lean and of
   Isabelle. *)

Fixpoint ins (a : nat) (l : list nat) : list nat :=
  match l with
  | [] => [a]
  | b :: l' => if a <=? b then a :: b :: l' else b :: ins a l'
  end.

Fixpoint isort (l : list nat) : list nat :=
  match l with
  | [] => []
  | a :: l' => ins a (isort l')
  end.

Lemma ins_perm (a : nat) (l : list nat) : Permutation (ins a l) (a :: l).
Proof.
  induction l as [| b l IH]; simpl.
  - apply Permutation_refl.
  - destruct (a <=? b).
    + apply Permutation_refl.
    + apply perm_trans with (b :: a :: l).
      * apply perm_skip. exact IH.
      * apply perm_swap.
Qed.

Lemma isort_perm (l : list nat) : Permutation (isort l) l.
Proof.
  induction l as [| a l IH]; simpl.
  - apply perm_nil.
  - apply perm_trans with (a :: isort l).
    + apply ins_perm.
    + apply perm_skip. exact IH.
Qed.

Lemma ins_sorted (a : nat) (l : list nat) :
  StronglySorted le l -> StronglySorted le (ins a l).
Proof.
  intros H. induction H as [| b l Hs IH Hall]; simpl.
  - repeat constructor.
  - destruct (a <=? b) eqn:E.
    + apply Nat.leb_le in E.
      constructor.
      * constructor; assumption.
      * constructor.
        -- exact E.
        -- eapply Forall_impl; [| exact Hall]. intros c Hc. lia.
    + apply Nat.leb_gt in E.
      constructor.
      * exact IH.
      * apply Forall_forall. intros c Hc.
        eapply Permutation_in in Hc; [| apply ins_perm].
        destruct Hc as [Hc | Hc].
        -- subst. lia.
        -- rewrite Forall_forall in Hall. apply Hall. exact Hc.
Qed.

Lemma isort_sorted (l : list nat) : StronglySorted le (isort l).
Proof.
  induction l as [| a l IH]; simpl.
  - constructor.
  - apply ins_sorted. exact IH.
Qed.

(* The contract. *)
Theorem isort_spec (l : list nat) :
  StronglySorted le (isort l) /\ Permutation (isort l) l.
Proof.
  split; [apply isort_sorted | apply isort_perm].
Qed.

(* ---------------------------------------------------------------------- *)
(* E3. The number of decimal digits                                        *)
(* ---------------------------------------------------------------------- *)

(* Fixpoint accepts a recursive call only on a structural part of the
   argument. The call here is on n / 10, so Rocq rejects the definition.
   "Fail" lets the file continue. *)
Fail Fixpoint digits (n : nat) : nat :=
  if n <? 10 then 1 else 1 + digits (n / 10).

(* A form that Rocq accepts: the command Function with a measure. Rocq asks
   for a proof that the measure becomes smaller at the recursive call. The
   command also gives the equation of digits and an induction rule. *)
Function digits (n : nat) {measure (fun m => m) n} : nat :=
  if lt_dec n 10 then 1 else 1 + digits (n / 10).
Proof.
  intros n Hge _. apply Nat.div_lt; lia.
Defined.

(* The contract. The proof uses the induction rule of the definition. *)
Theorem lt_pow_digits (n : nat) : n < 10 ^ digits n.
Proof.
  functional induction (digits n).
  - simpl. lia.
  - change (1 + digits (n / 10)) with (S (digits (n / 10))).
    rewrite Nat.pow_succ_r'.
    pose proof (Nat.div_mod_eq n 10).
    pose proof (Nat.mod_upper_bound n 10).
    lia.
Qed.

(* A second form that Rocq accepts: the attribute Program with a measure.
   It gives the same obligation. It gives no equation and no induction rule. *)
Program Fixpoint digits' (n : nat) {measure n} : nat :=
  match lt_dec n 10 with
  | left _ => 1
  | right _ => 1 + digits' (n / 10)
  end.
Next Obligation.
  change (n / 10 < n). apply Nat.div_lt; lia.
Qed.

(* ---------------------------------------------------------------------- *)
(* E4. The task removeElement of VERINA, with a list in place of the array *)
(* ---------------------------------------------------------------------- *)

(* nth takes a third argument: the value for an index outside the list. The
   conversion must choose that value. Here it is 0. *)

Definition remove_element_pre (s : list Z) (k : nat) : Prop :=
  k < length s.

Definition remove_element (s : list Z) (k : nat) : list Z :=
  firstn k s ++ skipn (S k) s.

Definition remove_element_post (s : list Z) (k : nat) (res : list Z) : Prop :=
  length res = length s - 1 /\
  (forall i, i < k -> nth i res 0%Z = nth i s 0%Z) /\
  (forall i, i < length res -> k <= i -> nth i res 0%Z = nth (i + 1) s 0%Z).

Theorem remove_element_spec (s : list Z) (k : nat) :
  remove_element_pre s k ->
  remove_element_post s k (remove_element s k).
Proof.
  unfold remove_element_pre, remove_element_post, remove_element.
  intros Hk.
  assert (Hlen : length (firstn k s ++ skipn (S k) s) = length s - 1).
  { rewrite length_app, length_firstn, length_skipn. lia. }
  split; [exact Hlen | split].
  - intros i Hi.
    rewrite app_nth1 by (rewrite length_firstn; lia).
    rewrite nth_firstn.
    apply Nat.ltb_lt in Hi. rewrite Hi. reflexivity.
  - intros i Hi Hki.
    rewrite app_nth2 by (rewrite length_firstn; lia).
    rewrite length_firstn, nth_skipn.
    f_equal. lia.
Qed.

(* ---------------------------------------------------------------------- *)
(* E5. A failure as a value                                                *)
(* ---------------------------------------------------------------------- *)

Definition add_u8 (a b : nat) : option nat :=
  if a + b <? 256 then Some (a + b) else None.

Theorem add_u8_spec (a b r : nat) :
  add_u8 a b = Some r -> r = a + b /\ r < 256.
Proof.
  unfold add_u8. destruct (a + b <? 256) eqn:E; intros H.
  - injection H as H. apply Nat.ltb_lt in E. lia.
  - discriminate H.
Qed.

(* ---------------------------------------------------------------------- *)
(* E6. A datatype that is not uniform                                      *)
(* ---------------------------------------------------------------------- *)

(* The argument of the type changes from A to A * A in the recursive
   occurrence. Rocq accepts this form directly. *)
Inductive nest (A : Type) : Type :=
  | NNil : nest A
  | NCons : A -> nest (A * A) -> nest A.

(* ---------------------------------------------------------------------- *)
(* What one text means outside its domain                                  *)
(* ---------------------------------------------------------------------- *)

(* The value of an index outside the list is the third argument of nth. *)
Example nth_outside : nth 0 ([] : list nat) 7 = 7.
Proof. reflexivity. Qed.

Example sub_stops_at_zero : 7 - 9 = 0.
Proof. reflexivity. Qed.

Example div_by_zero : 7 / 0 = 0.
Proof. reflexivity. Qed.
```

## Appendix D. The probes behind the other [R] claims

Each probe is a short text that one proof assistant ran on 13 December 2026, with its answer.
The probes are not in the files of appendices A and B, because most of them are texts that a
proof assistant rejects.

**Lean 4.36.0.**

```lean
-- 1. The form of E6 with a parameter. Lean rejects it.
inductive Nest (α : Type) where
  | nil : Nest α
  | cons : α → Nest (α × α) → Nest α
```

```
error(lean.inductiveParamMismatch): Mismatched inductive type parameter in
  Nest (α × α)
The provided argument
  α × α
is not definitionally equal to the expected parameter
  α

Note: The value of parameter `α` must be fixed throughout the inductive declaration. Consider making this parameter an index if it must vary.
```

```lean
-- 2. A function with no proof that it ends. Lean accepts the definition and rejects the proof.
partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n % 2 = 0 then 1 + collatz (n / 2) else 1 + collatz (3 * n + 1)

example : collatz 1 = 0 := by unfold collatz; simp
```

```
error: Tactic `unfold` failed to unfold `collatz` in
  collatz 1 = 0
```

```lean
-- 3. A proof as an argument, and a type that depends on a value. Lean accepts both.
def headOf (l : List Nat) (h : l ≠ []) : Nat :=
  match l, h with
  | x :: _, _ => x

example : headOf [3, 4] (by simp) = 3 := rfl

def firstOfVector (v : Vector Nat (n + 1)) : Nat := v[0]
```

```lean
-- 4. The induction rule of E3.
#check @digits.induct
```

```
digits.induct : ∀ (motive : Nat → Prop),
  (∀ (x : Nat), x < 10 → motive x) → (∀ (x : Nat), ¬x < 10 → motive (x / 10) → motive x) → ∀ (n : Nat), motive n
```

5. The Lean file of appendix A without its two lines `set_option`. Lean gives this warning for
   `removeElement` and for `removeElement_post`.

```
warning: Variable name `h_precond` is not explicitly referenced.
```

**Isabelle2026.** The command was `isabelle process_theories -O`, on a theory that imports
`Main`.

```isabelle
(* 1. The datatype of E6. Isabelle rejects it. *)
datatype 'a nest = NNil | NCons 'a "('a × 'a) nest"
```

```
*** Wrong type arguments in recursive type "('a ×
***    'a) nest" (expected "'a nest")
*** At command "datatype"
```

```isabelle
(* 2. The definition of E3, and its induction rule. *)
fun digits :: "nat ⇒ nat" where
  "digits n = (if n < 10 then 1 else 1 + digits (n div 10))"

thm digits.induct
```

```
Found termination order: "size <*mlex*> {}"
(⋀n. (¬ n < 10 ⟹ ?P (n div 10)) ⟹ ?P n) ⟹ ?P ?a0.0
```

```isabelle
(* 3. An index outside a list. *)
lemma "([] :: nat list) ! 0 = 0"
  nitpick
  oops
```

```
Nitpicking formula...
Nitpick found a counterexample:
  Empty assignment
```

```isabelle
(* 4. The form of "sorted". *)
thm sorted_wrt.simps
```

```
sorted_wrt ?P [] = True
sorted_wrt ?P (?x # ?ys) = (Ball (set ?ys) (?P ?x) ∧ sorted_wrt ?P ?ys)
```

5. A theory that imports `"HOL-Library.Multiset"` in a session that has `Main` only. Isabelle
   gives this answer, and the file `ROOT` of appendix B is the repair.

```
*** Bad import of theory "HOL-Library.Multiset": need to include sessions "HOL-Library" in ROOT
```

**Rocq 9.1.1**, in a container of the image `rocq/rocq-prover:9.1`.

```coq
(* 1. The definition of E3 with Fixpoint. Rocq rejects it. *)
Fixpoint digits (n : nat) : nat :=
  if n <? 10 then 1 else 1 + digits (n / 10).
```

```
Error:
Recursive definition of digits is ill-formed.
In environment
digits : nat -> nat
n : nat
Recursive call to digits has principal argument equal to
"n / 10" instead of a subterm of "n".
Recursive definition is:
"fun n : nat => if n <? 10 then 1 else 1 + digits (n / 10)".
```

```coq
(* 2. After the file of appendix C: what Function gives, and which axioms the proofs use. *)
Check digits_equation.
Check digits_ind.
Print Assumptions isort_spec.
Print Assumptions lt_pow_digits.
Print Assumptions remove_element_spec.
```

```
digits_equation
     : forall n : nat,
       digits n =
       (if Compare_dec.lt_dec n 10
        then 1
        else 1 + digits (PeanoNat.Nat.div n 10))
digits_ind
     : forall P : nat -> nat -> Prop,
       (forall (n : nat) (_x : n < 10),
        Compare_dec.lt_dec n 10 = left _x -> P n 1) ->
       (forall (n : nat) (_x : ~ n < 10),
        Compare_dec.lt_dec n 10 = right _x ->
        P (PeanoNat.Nat.div n 10) (digits (PeanoNat.Nat.div n 10)) ->
        P n (1 + digits (PeanoNat.Nat.div n 10))) ->
       forall n : nat, P n (digits n)
Closed under the global context
Closed under the global context
Closed under the global context
```

```coq
(* 3. The attribute Program gives no equation and no induction rule for digits'.
      Rocq accepts each line, so each name is absent. *)
Fail Check digits'_equation.
Fail Check digits'_ind.
Fail Check digits'_rect.
```

```coq
(* 4. The index of a list, and the library's own reverse with an accumulator. *)
Print nth.
Check rev_append_rev.
```

```
nth =
fun A : Type =>
fix nth (n : nat) (l : list A) (default : A) {struct l} : A :=
  match n with
  | 0 => match l with
         | [] => default
         | x :: _ => x
         end
  | S m => match l with
           | [] => default
           | _ :: l' => nth m l' default
           end
  end
     : forall [A : Type], nat -> list A -> A -> A
rev_append_rev
     : forall (A : Type) (l l' : list A), rev_append l l' = rev l ++ l'
```

```coq
(* 5. A proof as an argument, and a type that depends on a value. Rocq accepts both. *)
Definition head_of (l : list nat) (h : l <> []) : nat :=
  match l as l' return l' <> [] -> nat with
  | [] => fun h' => False_rect nat (h' eq_refl)
  | x :: _ => fun _ => x
  end h.

Definition first_of_vector {n : nat} (v : Vector.t nat (S n)) : nat := Vector.hd v.
```
