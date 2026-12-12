# 00. The setting: statements and the checker

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | Before part 1. It says what "all formal languages" means |
| Needs | Nothing |

## Definitions

**Formal system.** A formal system is a language together with a program, the *checker*. The
checker reads a text in the language and accepts it or rejects it. Lean, Rocq and Isabelle are
formal systems in this sense.

**Environment.** The environment is the set of definitions and proved theorems that a text can
use. It is fixed by the versions of the system and of its libraries. We write T for an
environment.

**Extension of the environment.** An extension of T is T together with new definitions and new
proved theorems. We write T + D for the extension of T by a list D of new definitions.

**Context of a statement.** The context of a statement is the part of the environment that the
statement relies on: each definition that it names, directly or through another definition, and
the proved theorems about those definitions.

**Statement.** A statement is a closed sentence of the language that is true or false in an
environment. "Closed" means that each variable in it is bound, for example by "for all".

**Certificate.** A certificate is a text that the checker accepts as a proof.

**Check.** A check is one run of the checker on four items: an environment T, a list of
statements A1 to An that are taken as assumptions, a statement B, and a certificate g. The result
is "accept" or "reject". "Accept" means: g proves B in T when A1 to An are assumed.

**The one assumption of the theory.** The formal system has a check of this form.

| Assistant | The form of the check |
|---|---|
| Lean, Rocq | g is a function that takes a proof of each Ai and gives a proof of B |
| Isabelle | g is a proof of the rule "from A1 to An, conclude B" |

## Why it is defined this way

- The definitions name nothing that only one assistant has. A claim that uses only these terms
  holds for each system with such a check. This is the exact meaning of "for all formal languages"
  in the thesis.
- The environment is a separate item because the same statement can be easy in one environment
  and hard in another.

## Limits

- A time limit is part of each real check. "Reject" can mean "wrong" or "too slow".
- A definition is not a statement, but a statement depends on the content of each definition
  that it names.

## Open questions

1. When are two statements the same? Three candidates: the same text; the same after bound
   variables are renamed; equal for the checker after definitions are unfolded. Files 02, 05 and
   06 depend on the answer.
2. Isabelle proves many statements inside a locale, which is a context with assumptions that many
   theorems share. Is a locale part of T, or part of each statement?

## History

- 24 November 2026. "Layer 1" of the thesis sketch.
- 25 November 2026. First version in this folder.
- 25 November 2026. Rewritten without terms or examples from the demo.
- 26 November 2026. "Extension of the environment" and "context of a statement" added. The
  owner: "the decomposition choices are mainly built upon the context avaliable".
