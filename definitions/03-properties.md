# 03. The properties of the graph

| | |
|---|---|
| Status | Draft 0.2, 25 November 2026. Most properties are adopted; three are ours |
| Part of the thesis | Part 2, the properties |
| Needs | [02](02-graph.md) |

Each property below is defined for the graph of file 02. "Adopted" means that an earlier work
gives the definition for a graph of the same form. "Ours" means that we state it here.

## Properties of reach

**Derivable from a set.** A statement S is derivable from a set L of vertices when the graph has
a derivation of S whose leaves are all in L. Adopted: Gallo and others (1993) call it
"B-connection" and give a method that takes time in proportion to the size of the graph (reported
by a reader).

**Provable in the graph.** S is provable in the graph when it is derivable from the set of
vertices that are proved directly.

**Necessary statement.** A statement N is necessary for S when N is in every derivation of S
from a given set of leaves. Adopted from planning, where it is called a "landmark" (Keyder,
Richter, Helmert, 2010; reported by a reader). Nobody has applied it to proofs.

## Properties of shape

**Fan-out.** The fan-out of a link is its number of children.

**Depth.** The depth of a derivation is the largest number of links on a path from its root to
a leaf.

**Width.** The width of a derivation is the largest number of its statements such that none of
them is below another. It is the largest number of statements that can be in work at the same
time. Ours for proofs; the notion is the "largest antichain" of order theory, stated here from
memory.

**Shared child.** A shared child is a vertex that is a child of two or more links of one
derivation. A derivation with a shared child is not a tree.

## Properties of one link

**Idle child.** A child of a link is idle when the checker still accepts the justification after
this child is removed from the assumptions. Ours.

**Independent children.** The children of a link are independent when no child names an object
that another child supplies, and no child assumes another child. Separate workers can prove
independent children at the same time. Ours; file 04 defines the two relations that it excludes.

**False child.** A child whose negation is provable. A link with a false child is a
decomposition, and it can never be part of a proof.

## Properties of cost

**Cost of a derivation.** Give each leaf a cost and each link a cost. The cost of a derivation is
the sum of the costs of its links and its leaves.

**Least-cost derivation.** The derivation of S with the smallest cost. When each statement is
counted one time for each use, the least cost follows a simple rule: add over the children of a
link, and take the smallest over the alternatives. Adopted: Knuth (1977), Martelli and Montanari
(1973), Lever (2026).

**Fact from the literature.** When a shared child is paid for one time only, the cheapest
derivation is NP-hard to find in general. Lever (2026) states this with a citation of Sahni
(1974); the sentence in Lever is checked by the writer, the 1974 source is not.

## Why these properties

- Reach says whether a set of lemmas is enough. It is the sufficiency of file 01 at the scale of
  a whole graph.
- Shape gives the numbers that the theory of scaling uses: depth and width (file 09).
- The properties of one link name what the definition of file 01 does not require.
- Cost is the base for the effectiveness of file 07.

## Example

In the graph of the Friendship Theorem (file 02), the link to the parent has a fan-out of 3. Its
children are not independent: children 2 and 3 speak of a degree d that child 1 supplies.

## Limits

- **The properties come from papers with different graphs.** Gallo and others have no unproved
  vertices. The planning work has no justifications. Each adopted definition must be checked
  against the graph of file 02; this is not done.
- **"Idle" is relative to one justification.** Another justification of the same link can need
  the child.
- **Whether a child is false is not decidable in general.**

## Open questions

1. One theory for all the properties is the fifth open point of survey N. Which of them have a
   proof that carries over to a graph with alternatives and unproved vertices?
2. Is width the right measure for work in parallel when the statements have different costs?
3. A "restating child" is not defined yet. It needs the relation between a child and its parent
   of file 04.

## History

- 25 November 2026. First version, after survey N. The earlier file had only fan-out, depth and
  size.
