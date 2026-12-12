# Survey N: earlier formalisations of decomposition as a graph

25 November 2026

## 1. The question and the method

**The question.** The owner plans a theory in three parts, in this order:

1. a definition of the decomposition of a statement that is to be proved;
2. a graph theory built on that definition: the graph, its properties, its linkage (links with a
   meaning), and an abstraction that gives the same graph for the same kind of decomposition in
   two proof assistants;
3. a conversion from a problem in a formal language into that graph.

Has any author already formalised this, or a close part of it? If so, we improve on that work.

**The method.** Three readers worked in parallel, one for each area: classical artificial
intelligence and graph theory; proof theory and proof assistants; machine learning for theorem
proving from 2017 to November 2026. Each reader opened primary sources and reported what it read
of each. Together they used about 730,000 tokens and about 290 tool calls. The third reader
reports 17 searches and about 30 primary sources; the other two give no count.

**The check.** The writer of this file checked a sample after the readers returned:

- the title, date and authors of 16 arXiv papers and 9 DOIs: all 25 agree with the reports. One
  detail: the journal article of Levi and Sirovich (1976) has the title "Generalized and/or
  graphs";
- 13 quoted phrases in five papers (Barkeshli and others; Lever; ProofEvolve; Sonoda and others;
  Sterling and Harper): all 13 are in the texts.

Tags in this file: **[V]** checked by the writer in the source. **[R]** reported by a reader
from the source and not checked again. **[U]** not verified by anybody.

## 2. The answer in short

**No work formalises the whole plan. The first half of part 2 exists and can be adopted. The
second half of part 2 and the whole of part 3 are open.**

- The base graph is old and exact: a graph of statements in which one link goes from a goal to a
  set of subgoals, with alternatives and with unproved statements (1972, 1975, 2006, and four
  papers of 2026).
- Most of the properties exist, each in a different paper with a different definition of the
  graph.
- No work for formal proofs gives a meaning to the link between a lemma and its theorem. The
  nearest work is in software requirements.
- No work shows that one decomposition, written in two proof assistants, gives the same abstract
  graph.
- No work converts one problem of a proof assistant into a decomposition graph.

Each "no work" rests on the searches of three readers in one session. It is not a full review.

## 3. Part by part

| Element of the plan | Who has it | How exact | What is missing |
|---|---|---|---|
| Definition of a decomposition | Kowalski 1972; Levi and Sirovich 1975; Smith 1985; Lever 2026; Sonoda and others 2026 | Exact in each | Each requires that the children are enough. None defines a decomposition by contribution with a remainder that can be large |
| The graph: statements, a link from a set of children to a parent, alternatives | Levi and Sirovich 1975; Autexier and others 2006; HyperTree Proof Search 2022; ProofEvolve 2026; Lever 2026; Barkeshli, Douglas, Freedman 2026 | Exact | Nothing; we adopt it |
| Statements that are not proved yet | Autexier and others 2006; the four systems of 2022 to 2026; Lean blueprints | Exact, as states of a search or as flags | In library graphs every vertex is proved |
| Property: the parent can be derived from a set of leaves | Gallo and others 1993 ("B-connection"); Autexier and others 2006 | Exact, with a linear-time method [R] | Nothing |
| Properties: depth, least-cost derivation | Knuth 1977; Gallo and others 1993; Lever 2026; Barkeshli and others 2026 | Exact | Nothing |
| Property: the cost when a child is shared | Martelli and Montanari 1973; Lever 2026 | Exact. Lever: to pay one time for a shared subgoal makes the cheapest solution NP-hard to find, with a citation of Sahni 1974 [V] | Nothing |
| Property: a vertex that lies on every derivation | Keyder, Richter, Helmert 2010 ("landmark"), for planning | Exact [R] | Not applied to proofs |
| Property: width (work in parallel) | One note of ours reports the largest antichain in a paper on informal arguments | Reported | Not in the papers on formal proofs |
| Linkage, child to parent | Darimont and van Lamsweerde 1996, for software requirements: named kinds of refinement such as "by case" and "by milestone" | Named patterns, each proved one time [R, abstract and a secondary source] | No work for formal proofs. A colour on a link names an inference rule or a kind of declaration, not a relation of statements |
| Linkage, child to child: one child supplies an object that another uses | Sterling and Harper 2017 ("telescope") | Exact [V] | Nothing; we adopt it |
| Linkage, child to child: the conditions together cover all cases | The requirements patterns only: cases "must be disjoint and cover the entire state space" [R, secondary] | Stated as a condition of a pattern | A relation in no graph of proofs |
| Abstraction that forgets names | TLA+ proof system 2012 (one obligation); Blaauwbroek 2024 (one Coq term); Wang and others 2017 | Exact, for one term in one assistant | None for a decomposition, and none across assistants |
| Abstraction as a mapping between formal systems | Giunchiglia and Walsh 1992 | Exact, for formulas [R] | Not for decomposition graphs |
| Abstraction as the collapse of a part of the graph to one vertex | Barkeshli, Douglas, Freedman 2026; TacMiner 2025 (for tactics) | A sketch; exact for tactics | Inside one formal system |
| Conversion of a language into a graph in which a step is a rewriting rule | Corradini, Rossi, Parisi-Presicce 1991, for logic programs; Gallo and others 1993, for propositional Horn clauses | Exact [R] | None starts from the language of a proof assistant |
| Conversion of a statement into a graph | Blaauwbroek 2024 (Coq); Wang and others 2017 and Paliwal and others 2019 (HOL Light) | Exact, one assistant each | A graph of the term, not of its decomposition |
| Match of a stored pattern to a goal | ProofEvolve 2026: a schema applies "when a typed substitution makes its conclusion definitionally equal to the goal" [V] | Exact, Lean only | By form only; nothing ranks the matches |

## 4. The six closest works

**Autexier, Benzmüller, Dietrich, Meier, Wirth, 2006.** "A Generic Modular Data Structure for
Proof Attempts Alternating on Ideas and Granularity". A structure with "two sorts of links:
justification hyper-links describe a relation of goal nodes to their sub-goal nodes, and
hierarchical edges point from justifications to other justifications they refine" [R]. A goal can
have alternative links. Open and closed vertices are defined by recursion. The content of a
vertex is a parameter, so no proof assistant is fixed. *This is the nearest earlier work to the
base graph of the plan, and it adds one idea that the plan lacks: the same step at two levels of
detail.*

**Levi and Sirovich, 1975 and 1976.** A "problem reduction hypergraph": the vertices are
problems, and each link is a reduction operator. Of the works on AND/OR graphs that were read,
only this one models subproblems that depend on each other [R].

**Gallo, Longo, Pallottino, Nguyen, 1993, with Ausiello, Franciosa, Frigioni, 2001.** The
standard theory of directed hypergraphs: when a vertex can be reached from a set of vertices,
depth, least-weight paths, cuts, and limits of hardness [R]. *Most of the planned properties are
here and can be adopted.*

**Barkeshli, Douglas, Freedman, April 2026.** "Artificial Intelligence and the Structure of
Mathematics". "A formal mathematical system determines the structure of a directed, ordered,
colored, acyclic hypergraph" [V]: a vertex is a provable proposition, a link is one use of an
inference rule, and the colour names the rule. It has depth, least cost, and abstraction as the
collapse of a part of the graph. The authors write: "A future project might be to extract some
'foundation-independent' picture of mathematics" [V]. *This is the nearest work to the whole idea.
Its graph is at the level of single inference rules, and its links have no relation of
statements.*

**ProofEvolve and Lever, 2026.** Both define the graph of goals and subgoals for Lean. Lever: "an
AND node is a decomposition of a goal into subgoals, whose validity an oracle (here the Lean
kernel) checks" [V]. ProofEvolve adds a stored schema with a rule of match [V]. Lever gives the
least cost of a solution and proves its method in Lean [R].

**Sonoda, Akiyama, Uezato, February 2026.** A proof graph for any proof system, in which a link
from v to w means "the proof of block v may call or consume block w" [V]. A vertex holds a set of
obligations. The actions on the graph are select, expand, order, reuse and close [R].

Three more works give one element each: Sterling and Harper 2017 for children that depend on
each other; Grov, Kissinger and Lin 2013 for wires with types such as "base" and "step", in a
graph of tactics; Smith 1985 for a theory with three parts, "Decompose", "Compose" and
"Directly_Solve".

## 5. The owner's definition beside the earlier ones

The owner's wording of 25 November 2026: a statement S is represented by C1 to Cn that contribute
to the proof of S.

- **Most earlier definitions are stronger.** Kowalski, Levi and Sirovich, Lever and ProofEvolve
  require that the children are enough for the parent, with a check.
- **Sonoda and others use the weaker relation.** "May call or consume" is "contributes".
- **Two works name the remainder.** Smith's "Compose" is the task that joins the solved parts.
  Dong, Mahankali and Ma (2024) define a node of a proof tree as "a tuple of premises, context, a
  theorem statement, and a conditional proof" [R]; the conditional proof is the proof of the
  parent from the children.
- **No work that was read measures how much of the proof the children carry.** The owner's
  wording makes this a matter of degree, and that is new among the works read.

**Decision of the owner after this survey, 25 November 2026.** Sufficiency is necessary: "if the
children cannot prove the parent we are unable to access their true effectiveness to decompose."
The definition in `definitions/01-decomposition.md` thus requires a checked justification, as
most earlier definitions do. Open point 6 of section 7 is withdrawn as a point about the
definition. The cost of the justification stays a question of effectiveness.

## 6. What we can adopt without change

| What | From |
|---|---|
| The graph of goals with links to sets of subgoals, and alternatives | Autexier and others 2006; Lever 2026 |
| Derivability from a set of leaves, depth, least-weight derivation | Gallo and others 1993; Knuth 1977 |
| The cost of a shared child, and its hardness | Martelli and Montanari 1973; Lever 2026 |
| A vertex on every derivation | Keyder, Richter, Helmert 2010 |
| Children in an order, where a later child can use an object of an earlier one | Sterling and Harper 2017 |
| A schema with a match by substitution | ProofEvolve 2026 |
| The form of a definition of abstraction: two systems and a mapping, with a statement of what the mapping keeps | Giunchiglia and Walsh 1992 |
| A link from a step to the finer steps that refine it | Autexier and others 2006 |
| A lower bound for the length of a proof without lemmas | Buss 2012, with credit to Statman and Orevkov [R] |

## 7. What is open

1. **Links with a meaning, for formal proofs.** A relation between the statement of a child and
   the statement of its parent: a case, a part, a stronger form, a new statement. The requirements
   patterns of 1996 are the model to improve on.
2. **Relations between the children.** "Supplies an object" exists. "The conditions cover all
   cases" does not exist as a relation of a graph.
3. **An abstraction across proof assistants,** with a statement of what it keeps. Barkeshli and
   others name this as a future project.
4. **A conversion from one problem of a proof assistant into a decomposition graph.**
5. **One theory that holds all the properties.** They are in separate papers with different
   graphs.
6. **A decomposition by contribution, with a measure of the remainder.**

## 8. Limits

- Each "none" rests on a limited search by three readers in one session.
- The readers read sections, not whole papers, for most works. The tables above say which.
- Not verified by anybody [U]: Nilsson's books of 1971 and 1980; the primary text of Knuth 1977;
  the body of Darimont and van Lamsweerde 1996; the originals of Statman and Orevkov; Lambek's
  multicategories; proof nets; the formal definition in Geuvers and Loeb 2007; an ITP 2026 paper
  on the extraction of structure from Lean and Rocq (Thakur and others); the web pages of
  "ProofAtlas", which are said to implement the hypergraph of Barkeshli and others in Lean.
- The title of arXiv 2601.00125 is "Constructing a Neuro-Symbolic Mathematician from First
  Principles". A reader reports that it matches a goal as a subgraph in a graph of terms; the
  writer did not check this.
- This file has no note for each work, as survey M has. The readers' reports are in the session
  only.

## 9. The works, with links

| Work | Link | Read by a reader |
|---|---|---|
| Kowalski 1972, And-or graphs, theorem-proving graphs and bi-directional search | https://www.doc.ic.ac.uk/~rak/papers/MI7.pdf | pages 167 to 174 |
| Martelli, Montanari 1973, Additive AND/OR graphs | https://ijcai.org/proceedings/1973/0001.pdf | sections 1 to 2 |
| Levi, Sirovich 1975, A problem reduction model for non independent subproblems | https://www.ijcai.org/Proceedings/75/Papers/049.pdf | sections 1 to 3 |
| Levi, Sirovich 1976, Generalized and/or graphs | https://doi.org/10.1016/0004-3702(76)90006-0 | metadata |
| Knuth 1977, A generalization of Dijkstra's algorithm | https://doi.org/10.1016/0020-0190(77)90002-3 | a secondary source only |
| Smith 1985, The design of divide and conquer algorithms | https://www.kestrel.edu/people/smith/pub/SCP85.pdf | sections 1 to 4 |
| Corradini, Rossi, Parisi-Presicce 1991, Logic programming as hypergraph rewriting | https://doi.org/10.1007/3-540-53982-4_16 | abstract, sections 1 to 2 |
| Giunchiglia, Walsh 1992, A theory of abstraction | https://cgi.cse.unsw.edu.au/~tw/aij92.pdf | sections 4 to 5 |
| Gallo, Longo, Pallottino, Nguyen 1993, Directed hypergraphs and applications | https://doi.org/10.1016/0166-218X(93)90045-P | a preprint, sections 1 to 5 |
| Erol, Hendler, Nau 1994, UMCP: a sound and complete procedure for hierarchical task-network planning | https://www.cs.umd.edu/~nau/papers/erol1994umcp.pdf | syntax and semantics |
| Darimont, van Lamsweerde 1996, Formal refinement patterns for goal-driven requirements elaboration | https://doi.org/10.1145/239098.239131 | abstract |
| Ausiello, Franciosa, Frigioni 2001, Directed hypergraphs: problems, algorithmic results, and a novel decremental approach | https://doi.org/10.1007/3-540-45446-2_20 | a report version, sections 1 to 3 |
| Denney, Power, Tourlas 2006, Hiproofs: a hierarchical notion of proof tree | https://doi.org/10.1016/j.entcs.2005.11.063 | a preprint of 2003, sections 1 to 4 |
| Autexier, Benzmüller, Dietrich, Meier, Wirth 2006, A generic modular data structure for proof attempts alternating on ideas and granularity | https://doi.org/10.1007/11618027_9 | sections 1 to 3 |
| Hughes 2006, Proofs without syntax | https://arxiv.org/abs/math/0408282 | definition and theorem |
| Geuvers, Loeb 2007, Natural deduction via graphs | https://doi.org/10.1017/S0960129507006123 | abstract |
| Aspinall, Denney, Lüth 2010, Tactics for hierarchical proof | https://doi.org/10.1007/s11786-010-0025-6 | sections 1 to 2 |
| Keyder, Richter, Helmert 2010, Sound and complete landmarks for and/or graphs | https://ai.dmi.unibas.ch/research/reading_group/keyder-et-al-ecai2010.pdf | sections 1 to 4 |
| Rabe, Kohlhase 2011, A scalable module system | https://arxiv.org/abs/1105.0548 | introduction |
| Alama, Mamane, Urban 2012, Dependencies in formal mathematics | https://arxiv.org/abs/1109.3687 | section 2 |
| Cousineau and others 2012, TLA+ proofs | https://arxiv.org/abs/1208.5933 | section 4 |
| Buss 2012, Sharpened lower bounds for cut elimination | https://doi.org/10.2178/jsl/1333566644 | sections 1 to 3 |
| Grov, Kissinger, Lin 2013, A graphical language for proof strategies | https://arxiv.org/abs/1302.6890 | sections 2 to 5 |
| Sterling, Harper 2017, Algebraic foundations of proof refinement | https://arxiv.org/abs/1703.05215 | abstract, sections 1 and 3 |
| Lample and others 2022, HyperTree Proof Search | https://arxiv.org/abs/2205.11491 | extracts and an appendix |
| Blaauwbroek 2024, The Tactician's Web of large-scale formal knowledge | https://arxiv.org/abs/2401.02950 | sections 1 to 2 |
| Dong, Mahankali, Ma 2024, Formal theorem proving by rewarding LLMs to decompose proofs hierarchically | https://arxiv.org/abs/2411.01829 | section 2 |
| Xin and others 2025, TacMiner | https://arxiv.org/abs/2503.24036 | the definitions of section 4 |
| Zhu and others 2026, LeanArchitect | https://arxiv.org/abs/2601.22554 | section 3.3 |
| Sonoda, Akiyama, Uezato 2026, Exponential sample complexity separation | https://arxiv.org/abs/2602.10512 | sections 1 to 2, an appendix |
| Barkeshli, Douglas, Freedman 2026, Artificial intelligence and the structure of mathematics | https://arxiv.org/abs/2604.06107 | sections 1 to 3 |
| Ye, Guan and others 2026, ProofEvolve | https://arxiv.org/abs/2608.26334 | sections 3 to 4.3 |
| Jain and others 2026, LEVER | https://arxiv.org/abs/2610.11862 | sections 1 and 3, parts of two appendices |
| Chen and others 2026, DAPS | https://arxiv.org/abs/2610.41536 | extracts |
