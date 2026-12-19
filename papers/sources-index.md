# Index of sources and of documents

18 December 2026. This file lists each source that was checked for the universal harness, by
subject, and each document that was made from them. It starts with the stage of 12 December
2026. For the earlier stages it points to the surveys that hold their own lists (section 12).

**How to read a row.** "How it was checked" says how far the source was read.

- *Read by a reader*: an agent opened the source and reported quotations. The writer of the
  survey did not open it.
- *Abstract only*: a reader opened the abstract.
- *Files read*: the writer read the files on the owner's machine. *Run*: a proof assistant or a
  script ran them.
- *Search summary*: the summary of a search result. The source was not opened.
- *Earlier survey*: an earlier survey of this repository read it.
- *Memory*: from the memory of the writer. Not checked.

"Used in" gives the survey and its section. Q, R, S, T, U and V are the surveys of section 11.

## 1. Sets of problems

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| NTP4VC, the paper (Xu and others, 2026) | https://arxiv.org/abs/2601.18944 | Read by a reader: sections 1 to 7 and appendices A to G | Q 4.2, 4.3, 9.2 |
| NTP4VC, the repository | https://github.com/xqyww123/NTP4VC , commit `3ff8817c` of 9 August 2026 | Files read and counted. Three library files and one condition run in Rocq | S 5 |
| PutnamBench, the paper | https://arxiv.org/abs/2407.11214 | Read by a reader: section 3 and section 4.1 | Q 4.2, 4.3 |
| PutnamBench, the repository | https://github.com/trishullab/PutnamBench , commit `5fb50bbc` of 8 December 2026 | Files read and counted. Five problems run in Lean, Isabelle and Rocq | S 4 |
| ITPEval, version 2 (Wu, George, Anandkumar) | https://arxiv.org/abs/2607.19407 ; data at https://huggingface.co/datasets/jiayi005/ITPEval | Read by a reader, the whole page. The data was not opened | Q 9.1 |
| VERINA (Ye and others, 2025) | https://arxiv.org/abs/2505.23135 | Read by a reader, version 2 | R 4.4, 6, 7 |
| miniCodeProps (Lohn, Welleck, 2024) | https://arxiv.org/abs/2406.11915 | Read by a reader | R 6, 7 |
| AlgoVeri | https://arxiv.org/abs/2602.09464 | Read by a reader, about half of the page | Q 4.3 |
| RVBench (Zhong, Si, 2025) | https://arxiv.org/abs/2509.25197 | Read by a reader | U 6 |
| CLEVER, and a later audit of it | https://arxiv.org/abs/2505.13938 , https://arxiv.org/abs/2605.23772 | Search summary | R 6 |
| FVAPPS | https://arxiv.org/abs/2502.05714 | Search summary | R 6 |
| Vericoding (Bursuc and others) | https://arxiv.org/abs/2509.22908 | Search summary | Q 4.3 |
| TIP, "Tons of Inductive Problems" | https://tip-org.github.io | Search summary | Q 9.3 |
| TOOLympics 2019 | https://link.springer.com/chapter/10.1007/978-3-030-17502-3_1 | Search summary | Q 9.3 |
| Vero | https://rdi.berkeley.edu/blog/vero | Search summary | U 6 |
| VeriBench | A PDF that no reader could open | Not read | R 6 |

## 2. One representation, and conversions between tools

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Why3, the site and the manual, version 1.9.0 | https://www.why3.org/ , https://www.why3.org/doc/itp.html | Read by a reader | T 3.1 |
| Aeneas | https://github.com/AeneasVerif/aeneas | Read by a reader, the public page | R 8, T 3.2 |
| TPTP, two pages | https://tptp.org | Search summary | Q 4.1, 4.4 |
| Hets (Mossakowski, Maeder, Lüttich, 2007) | TACAS 2007 | Search summary | Q 4.1 |
| Math-in-the-Middle (Dehaye and others, 2016) | https://arxiv.org/abs/1603.06424 | Search summary | Q 4.1 |
| KELPS | https://arxiv.org/abs/2507.08665 | Earlier survey (L), the abstract | Q 4.1 |
| OMDoc/MMT; Dedukti and OpenTheory; miniF2F in Rocq | See survey L | Earlier survey (L) | Q 4.1, 4.2 |

### 2.1 One result from parts that different proof assistants proved

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Assaf, Cauderlier, "Mixing HOL and Coq in Dedukti" (2015) | https://arxiv.org/abs/1507.08721 | Read by a reader | V 3.1 |
| Gross, a Lean translation of 1,276 statements with proofs that each is isomorphic to the Rocq statement (January 2026) | The thread "Autotranslation of Logical Foundations from Rocq to Lean", Zulip archive of the Lean community | Read by a reader | V 3.2 |
| ITPEval, the abstract at a workshop of ICML 2026 | https://icml.cc/virtual/2026/82620 | Read by a reader | V 4 |
| Cohen, Johnson-Freyd, "A Formalization of Core Why3 in Coq" (POPL 2024) | https://www.osti.gov/biblio/2311377 | Abstract only | V 3.3 |
| The Distributed Assertion Management Framework (Al Wardani, Chaudhuri, Miller, 2023) | https://distributed-assertions.github.io/ | Read by a reader, the site. The paper could not be opened | V 3.4 |
| Kirsch, "A Calculus of Fidelity-Graded Translations" (2026) | https://arxiv.org/abs/2607.14137 | Abstract only | V 3.4 |
| A paper of 2026 on the alignment of the libraries of HOL Light and of Rocq | Identifier not confirmed | Search summary | V 3.2 |
| "MiniF2F in Rocq" | https://arxiv.org/abs/2503.04763 | Search summary | V 6 |
| The package `why3-coq`, the Coq realizations of the theories of Why3 | https://ocaml.org/p/why3-coq/1.5.1 | Search summary | V 3.3 |
| Thiré, the export of an arithmetic library; OpenTheory; Babel-formal; the classification of alignments (Müller and others, 2017) | See survey L, section 4, and `local/core-papers.md` | Earlier survey (L); the last one read by the assistant | V 3.1 |
| DSLean (arXiv:2602.18657) | https://arxiv.org/abs/2602.18657 | Opened by mistake, title and authors only | V 6 |

### 2.2 A guarantee for the conversion from a specification to a statement

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Cohen, Johnson-Freyd, "A Formalization of Core Why3 in Coq" (POPL 2024) | https://www.osti.gov/pages/servlets/purl/2311377 | Read by the assistant on 19 December 2026: sections 1, 2, 6, 7.2, 7.4 and 7.5, as text from the PDF | W 4.1, 4.3, 6 |
| Parthasarathy, Dardinier, Bonneau, Müller, Summers, "Towards Trustworthy Automated Program Verifiers" (PLDI 2024) | https://arxiv.org/abs/2404.03614 | Read by a reader; a part of section 4.5 and the start of section 5 as a summary | W 4.2 |
| The manual of Why3, version 1.9.0, on realizations and on drivers | https://www.why3.org/doc/itp.html , https://www.why3.org/doc/technical.html | Read by a reader: section 10.2 in full, sections 12.3 to 12.5 in part | W 4.3 |
| The manual of Why3, version 1.9.0, the foreword and chapter 7, "Other Input Formats" (micro-C, micro-Python, MLCFG, Coma) | https://www.why3.org/doc/foreword.html , https://www.why3.org/doc/input_formats.html | Read by a reader on 19 December 2026 | `local/thesis-refining.md`, step 89 |
| The standard library of Why3, file `stdlib/int.mlw`, module `ComputerDivision` | https://raw.githubusercontent.com/AdaCore/why3/master/stdlib/int.mlw | Read by the assistant on 19 December 2026 | W 5 |
| The drivers and the realizations of Why3 for Rocq and for Isabelle: `drivers/coq-common.gen`, `drivers/coq.drv`, `lib/coq/int/ComputerDivision.v`, `lib/coq/int/EuclideanDivision.v`, `lib/isabelle/Why3_Int.thy`, and the list of the folder `drivers/` | https://github.com/AdaCore/why3 , branch `master` | Read by the assistant on 19 December 2026 | W 4.7 |
| SMT-LIB, version 2.7, the theories `Ints` and `Reals` | https://smt-lib.org/theories-Ints.shtml , https://smt-lib.org/theories-Reals.shtml | Read by a reader | W 4.7 |
| An answer of November 2023 that Why3 has no support for Lean | The archive of the Lean community, topic "why3 support for lean4" | Search summary | W 4.7 |
| The README of hol2dk | https://github.com/Deducteam/hol2dk | Read by a reader | W 4.5 |
| Blanqui, "Translating HOL-Light proofs to Coq" (LPAR 2024) | https://doi.org/10.29007/6k4x | Not read. Search summary and the README of hol2dk | W 4.5 |
| Mei, Douglas, "Beyond LLM Judge: Mechanical Verification for Agentic Autoformalization" (2026) | https://arxiv.org/abs/2610.20573 | Read by a reader: sections 1 to 6.1 word for word | W 4.6 |
| Amrollahi, Lopez, Barrett, "Faithful Autoformalization via Roundtrip Verification and Repair" (2026) | https://arxiv.org/abs/2604.25031 | Read by a reader: sections 1 to 6.2 word for word; the results as a summary, not used | W 4.6 |
| Institutions and comorphisms; the borrowing of proofs; the tool Hets | Papers found by a search, not opened | Search summary | W 4.4 |
| Parthasarathy, Müller, Summers, "Formally Validating a Practical Verification Condition Generator" (CAV 2021) | https://link.springer.com/10.1007/978-3-030-81688-9_33 | Not read. One sentence on it in the paper of 2024 | W 4.2 |
| The thesis of Cohen (Princeton, 2025); "Beyond Compilation" (NeurIPS 2026) | Not opened | Search summary | W 4.1, 8 |

## 3. The choice of a tool for a problem

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Where4 (Healy, Monahan, Power) | https://arxiv.org/abs/1701.08466 | Search summary | Q 4.4 |
| SATzilla; MachSMT | Not recorded | Search summary | Q 4.4 |
| "Bias in Algorithm Portfolio Performance Evaluation" | IJCAI 2016 | Search summary | Q 4.4 |
| CoCo-Prover (2026) | Not recorded | Search summary | Q 4.4 |

## 4. Tools for the verification of programs

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Frama-C WP | https://www.frama-c.com/fc-plugins/wp.html | Read by a reader | T 3.1 |
| Boogie | https://github.com/boogie-org/boogie | Read by a reader, the README | T 3.1 |
| Dafny | https://dafny.org/ | Read by a reader, in part | T 3.1 |
| Viper | https://www.pm.inf.ethz.ch/research/viper.html | Read by a reader | T 3.1 |
| B3 (Gladshtein, Leino, 2026) | https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITP.2026.11 | Abstract only | T 3.1 |
| Corten (Farka and others, 2026) | https://arxiv.org/abs/2609.04372 | Read by a reader. Its table 3 was not read | T 3.2, 3.4 |
| "Surveying the Rust Verification Landscape" (Le Blanc, Lam, 2024) | https://arxiv.org/abs/2410.01981 | Read by a reader, to section 5 | T 3 |
| An ACL2 back end for Aeneas (McCarthy, 2026) | https://arxiv.org/abs/2612.05755 | Abstract only | T 3.2 |
| The generator of verification conditions of Lean: the tutorial on `mvcgen` for Lean 4.36.0, and the release notes of Lean 4.35.0 on `vcgen` | https://lean-lang.org/doc/tutorials/4.36.0/mvcgen/ , https://lean-lang.org/doc/reference/4.36.0/releases/v4.35.0/ | Read by a reader, the first part of each page word for word. The first example was run with Lean 4.36.0 | W 4.8 |
| Loom, a framework for verifiers in Lean; Velvet, a verifier in the style of Dafny in Lean | https://reservoir.lean-lang.org/@verse-lab/Loom , https://github.com/verse-lab/velvet | Read by a reader, the two public pages. The papers (POPL 2026, CAV 2026) were not opened | W 4.8 |
| Strata, a platform in Lean for intermediate languages and verification conditions | https://github.com/strata-org/Strata | Search summary | W 4.8 |
| NTP4VC, the public repository on 19 December 2026: the head of `main`, the history of `lib/Rocq4Why3/BuiltIn.yaml`, and issue 1, "Inconsisntencies in libraries" (8 December 2026) | https://github.com/xqyww123/NTP4VC , https://github.com/xqyww123/NTP4VC/issues/1 | Read by the assistant through the public interface of GitHub. The issue was read in full. The commit `3ff8817c` was downloaded as one archive and read by a program | `local/ntp4vc-fault/ntp4vc-rocq-fault.md`, section 7 |
| NTP4VC, the paper, on its own translation and on how it checks the rules | https://arxiv.org/abs/2601.18944 , version 2 | Read by a reader on 19 December 2026: sections 1 to 5 word for word, the rest as a summary | W 4.8 |
| AutoCorrode | https://github.com/awslabs/AutoCorrode | Read by a reader | R 8, T 3.2 |
| seL4, the pages on verification | https://sel4.systems/Verification/ | Read by a reader | T 3.2 |
| FM-Agent (Ding, Wang, Chen, 2026) | https://arxiv.org/abs/2604.11556 | Read by a reader | U 6 |
| AutoRocq; RAIN | https://arxiv.org/abs/2511.17330 , https://arxiv.org/abs/2610.30759 | Search summary | R 10 |
| LeanDY | https://arxiv.org/abs/2607.03406 | Search summary | Q 9.3 |
| AutoSpec+ | A demo paper of ACL 2026 | Search summary | U 6 |

## 5. The practice of verification

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| "Toward Practical Deductive Verification" (Brugger, Denis, Müller, 2026) | https://arxiv.org/abs/2510.20514 | Read by a reader, version 2 | T 4 |
| "Lessons Learned So Far From a Community Effort to Verify the Rust Standard Library" (Le Blanc, Lam, 2025) | https://arxiv.org/abs/2510.01072 | Read by a reader | T 3.3, 3.4 |
| "A Rust-to-Lean Verification Pipeline with AI Provers" (Klaus, Conejero, Tolmach, 2026) | https://arxiv.org/abs/2605.30106 | Read by a reader | T 3.2 |
| Fang, Xiong, "Trustworthy Software Project Generation" (2026) | https://arxiv.org/abs/2605.26017 | Read by a reader: the abstract, the rest as a summary | Q 4.3 |
| "Systems Correctness Practices at Amazon Web Services" (2025) | Communications of the ACM | Not read. The site refused the reader | T 6 |
| "Formal Methods in Industry" (ter Beek and others, 2024) | Formal Aspects of Computing | Not read. The site refused the reader | T 6 |

## 6. Provers and agents, with their results

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| EasyProver, with the generator Aegis (2026) | https://arxiv.org/abs/2610.38174 | Read by a reader | R 7, S 6 |
| Eureka (2026) | https://arxiv.org/abs/2611.41292 | Read by a reader | R 7 |
| Viennot, Baudart, Lelarge (2026), a tool server for Rocq and Lean | https://arxiv.org/abs/2609.39544 | Read by a reader | Q 4.6 |
| LEAP (Kung and others, 2026) | https://arxiv.org/abs/2606.03303 | Read by a reader, section 2.5 | U 5 |
| Quarry, "Planning to Hammer" (Zhang and others, 2026) | https://arxiv.org/abs/2606.17981 | Read by the assistant on 29 November 2026 | `local/core-papers.md`; U 5 |
| "Agentic Proving for Program Verification" (Sosso, Arora, Spitters, 2026) | https://iclr.cc/virtual/2026/10017399 | Abstract only | T 4 |
| Mechanic | https://arxiv.org/abs/2603.24465 ; also `papers/mechmath-2603.24465/` | Search summary on 18 December; survey M holds a note | U 5 |
| Prover Agent; Isabellm | https://arxiv.org/abs/2506.19923 ; the second was not recorded | Search summary | U 5 |
| COPRA; ProofWala | See survey L | Earlier survey (L) | Q 4.6 |

## 7. Who checks a specification

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Lahiri, "Intent Formalization: A Grand Challenge" (2026) | https://arxiv.org/abs/2603.17150 | Read by a reader | U 4 |
| Lahiri, "Evaluating LLM-driven User-Intent Formalization" (2024) | https://arxiv.org/abs/2406.09757 | Read by a reader | U 4 |
| "Validating Autoformalized Specifications via Contrapuntal Languages" (Dai and others, 2026) | https://arxiv.org/abs/2610.30059 | Read by a reader | U 4 |
| Prove2Me (Chen and others, 2026), on what a person fixes and what the agents decide | https://arxiv.org/abs/2608.28433 ; `papers/prove2me-2608.28433/` | Read by the assistant on 19 December 2026: sections 2, 3.3, 4.4, 5 and 7, from the text of `paper.pdf`. The full note is of 21 November 2026 | The note, section 10; `local/thesis-refining.md`, step 84; W 6 |

## 8. The decomposition, the order of the work, and wasted work

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| HiveMind (Agyemang and others, 2026) | https://arxiv.org/abs/2604.17111 | Read by a reader: the abstract and section 5.5 | U 7 |
| Simon, Kadane, "Optimal Problem-Solving Search: All-or-None Solutions" (1975) | Artificial Intelligence 6, pages 235 to 247 | Search summary | U 7 |
| Barnett, "Optimal Searches From AND and OR Nodes" (1983) | https://ijcai.org/proceedings/1983/191 | Search summary | U 7 |
| Geiger and Barnett (1991); a paper of AAAI 2002 | Titles not seen | Search summary | U 7 |
| SquidAgent | https://arxiv.org/abs/2610.08647 | Search summary | U 7 |
| Graham (1969); Brent (1974), the bounds on a schedule | See `definitions/09-development-and-scaling.md` | Memory; the two references are checked | U 7 |

## 9. Documentation and library files of the proof assistants

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| The documentation of Rocq 9.0, six pages | https://rocq-prover.org/doc/V9.0.0/ | Read by a reader, in short excerpts | R 4 |
| The core library of Lean 4.36.0 | The toolchain on the owner's machine | Files read | R 4.1, 4.2 |
| The distribution of Isabelle2026 | `D:\Isabelle2026\src\HOL` on the owner's machine | Files read | R 4 |
| Mathlib, commit `e1545ebe` of 12 November 2026 | `D:\lw\mathlib4` on the owner's machine | Run | S |
| std++ 1.12.0 for Rocq | The package `coq-stdpp`, in a container | Run | S 5 |

## 10. Comparisons of proof assistants

| Source | Where | How it was checked | Used in |
|---|---|---|---|
| Wiedijk's list of 100 theorems; "The Seventeen Provers of the World"; Tarjan's algorithm in Why3, Coq and Isabelle | See survey L | Earlier survey (L) | Q 4.5 |
| Nawaz and others, "A Survey on Theorem Provers in Formal Methods" (2019) | https://arxiv.org/abs/1912.03028 | Search summary | Q 4.5 |

## 11. What was made in this stage

**Surveys.**

| File | Date | Subject |
|---|---|---|
| `papers/survey-Q-results-2026-12-12.md` | 12 and 13 December | One representation for formal problems, and the choice of a proof assistant. Its section 9 has version 2 of ITPEval, NTP4VC read again, and the five routes |
| `papers/survey-R-results-2026-12-13.md` | 13 December | Route 3: a program written as functions of the logic. Six examples in Lean, Isabelle and Rocq, in its appendices |
| `papers/survey-S-results-2026-12-13.md` | 13 December | Option B: routes 1 and 2 on PutnamBench and NTP4VC. A defect of the Rocq side of NTP4VC. The files and the counting script are in its appendices |
| `papers/survey-T-results-2026-12-18.md` | 18 December | How programs are verified today, and what a harness can take in |
| `papers/survey-U-results-2026-12-18.md` | 18 December | A tool for one problem, with a person who reviews the decomposition |
| `papers/survey-V-results-2026-12-18.md` | 18 December | One result from parts that different proof assistants proved: four kinds of earlier work |
| `papers/survey-W-results-2026-12-19.md` | 19 December | A guarantee for the conversion from a specification to a statement of a proof assistant. What a realization check guarantees, with a Rocq file in its appendix. A first form of the claim that the thesis must prove |

**Pages.** The README of the repository lists the five artifacts, with their links. The page of 19 December 2026, "Universal harness workflow", shows the workflow and the checks of the harness.

**Files on the owner's machine only.** The folder `local/` is not in the repository.

| File or folder | What it holds |
|---|---|
| `local/ntp4vc-fault/` | A file that demonstrates the fault in the Rocq rules of NTP4VC, `ntp4vc-rocq-fault.md`, with a link to the file and line of each fact, a short text for a report, and two Rocq check files with their outputs |
| `local/harness-workflow-page/` | The page "Universal harness workflow" (`index.html`) and its three check files of the library search, in Lean, Rocq and Isabelle |
| `local/harness-design-2026-12-19.md` | The design of the harness after the decisions of 19 December, as one document for the supervisor. Draft 1 |
| `local/harness-concept-2026-12-18.md` | The framing of the harness as a tool for one problem, with the history of its versions |
| `local/thesis-refining.md`, steps 74 to 104 | The record of each decision and each step of this stage |
| `local/conversion-check/` | The two Rocq files of survey W, `sufficiency.v` and `examples.v`, their outputs, and the Lean file `mysum_mvcgen.lean` |
| `local/to-read.md`, section "For the universal harness" | The reading list, with the reason for each item |
| `local/core-papers.md` | The core papers of the thesis, by the part that each one supports |
| `local/route3-showcase/` | The three example files of survey R, the page, and the script that builds it |
| `local/option-b-showcase/` | The example files of survey S, the files of the check with std++, the scripts and the page |
| `D:\lw\data\putnambench`, `D:\lw\data\ntp4vc` | Copies of the two public data sets, at the commits of section 1 |

## 12. The earlier stages

Each survey below has its own list of sources. This index does not repeat them.

| File | Subject |
|---|---|
| `docs/research/survey-A-systems-2026-11-10.md` | About 45 systems that prove theorems with language models, 2022 to 2026 |
| `docs/research/survey-B-practice-2026-11-10.md` | The practice of automation in Isabelle and Lean, and lessons for an agent loop |
| `docs/research/survey-C-frontier-2026-11-10.md` | The results on IMO problems and on PutnamBench, with their costs |
| `docs/research/survey-D-verification-projects-2026-11-11.md` | Large verification projects, among them seL4 and AutoCorrode |
| `docs/research/survey-E-mathematics-projects-2026-11-11.md` | Large formalisations of mathematics, by agents and by persons |
| `docs/research/survey-F-decomposition-procedures-2026-11-11.md` | How 33 published harnesses and six local ones decompose |
| `docs/research/survey-G-claude-research-skills-2026-11-12.md` | Skills and agent definitions for research |
| `docs/research/survey-H-code-and-formal-search-2026-11-12.md` | Search in code and in formal libraries |
| `docs/research/survey-I-search-orchestration-2026-11-12.md` | Research with several agents, and a protocol for a harvest |
| `docs/research/survey-J-decomposition-automation-2026-11-15.md` | How the split of a goal was automated before the harnesses of survey F |
| `docs/research/survey-K-decomposition-experiments-2026-11-15.md` | What was measured about decomposition |
| `docs/research/survey-L-cross-prover-decomposition-2026-11-16.md` | Decomposition across proof assistants |
| `papers/survey-M-results-2026-11-21.md` | 28 works around two papers of November 2026. One folder for each work is in `papers/` |
| `papers/survey-N-results-2026-11-25.md` | Earlier formalisations of a decomposition as a graph |
| `papers/survey-O-results-2026-11-26.md` | How other works measure a prover |
| `papers/survey-P-results-2026-11-26.md` | HOL Light as a language for the thesis |

Two more lists are on the owner's machine: `local/core-papers.md`, and
`local/reference-check.md`, which holds the check of each reference of the proposal.

## 13. How to keep this file

Add one row when a source is checked, in the section of its subject, with how it was checked
and where it is used. Add one row to section 11 when a document is made.
