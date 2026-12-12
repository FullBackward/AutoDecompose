# 11. The terms of the library, and how they relate to the terms here

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026 |
| Part of the thesis | None. The library is the data of the thesis |
| Needs | All other files |

This file defines nothing new. `library/protocol.md` stays the authority for the library's own
terms, and a change to one of them needs a dated amendment of the protocol.

## The correspondence

| Term of the library | Meaning in the protocol | Term here | Difference |
|---|---|---|---|
| entry | One recorded decomposition, with its source and its evidence | One link of a decomposition graph (file 02) | A proof has many links. An entry records one of them |
| instance | "A parent goal, its children, the skeleton joining them and how each child closed" | An instance of a schema (file 05) | The library has instances and no schemas |
| anti-pattern | "A decomposition that failed: a false or insufficient child, a wrong definition, a statement that had to be corrected" | A proposed decomposition that is not sufficient, or a decomposition with a false child (files 01, 03) | The library has 1 such entry |
| parent, children | The statement that is decomposed; the lemmas or steps that the analyst listed | Parent, children (file 01) | The list of children is a judgement. The justification can use other lemmas of the same file |
| glue | The proof of the parent that joins the children | Justification (file 01) | The same. The library measures it in lines |
| move | One of 17 labels | The relations of file 04, and the kind of file 05 | One label for each entry; the 17 labels answer four different questions |
| scale | `tactic` or `theorem` | Whether the children are independent (file 03) | The same idea, with a test added |
| shape | Number of lemmas, depth, lines of glue, lines of each child | Fan-out, depth (file 03) | Lines are one candidate for the unit of size (file 08) |
| check `sufficiency` | Not run without a local toolchain | The check that makes a proposed decomposition a decomposition (file 01) | See the next section |
| check `build` | `ci-record` when the source project's own build covers the file | A check of the whole source file by its authors' system | It covers the proof, not our list of children |
| status | `draft`, `verified`, `accepted`, `flagged`, `deprecated` | None | The state of a record, not of a statement (file 07) |

## What the library has checked, in the terms of this folder

Counts of the latest record of each check, over the 229 entries (`library/checks/`, counted on
25 November 2026):

| Check | Result | Entries |
|---|---|---|
| `sufficiency` | not run | 226 |
| `build` | recorded from the source project's own build | 156 |
| `build` | not run | 68 |
| `glue-cites-children` | pass | 194 |

The owner decided on 25 November 2026 that sufficiency is necessary, because effectiveness cannot
be measured without it. For the library this means:

- **For 156 entries, sufficiency rests on the source project's build.** That build accepts the
  proof of the parent, and the proof uses the children. We did not run a check ourselves.
- **For the other entries, sufficiency is not shown.** By file 01 they are proposed
  decompositions.
- **Lean is installed since 21 November 2026,** so the check can run for the Lean entries whose
  sources build.

## Limits

- The move of an entry is the judgement of one labeller. No second labeller repeated the work.
- The number of entries for each move comes from the design of the harvest, so it is not a
  frequency.
- The library has no negative examples other than the 1 anti-pattern.

## Open questions

1. Should the library record, for each entry, the relations of file 04 beside the move? This
   needs an amendment of the protocol.
2. Should the check of file 01 become the library's `sufficiency` check for the Lean entries?
3. Should the children of an entry be all the lemmas of the file that the justification uses, as
   the compiler reports them, in place of the list by judgement?

## History

- 25 November 2026. First version.
- 25 November 2026. Terms changed to those of the rewritten files; the section on checks restated
  after the decision on sufficiency.
