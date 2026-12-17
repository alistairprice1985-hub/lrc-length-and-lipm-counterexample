# Two machine-checked results from an autonomous AI research run

Lean 4 proofs of (1) the exact maximum length of binary linear codes with minimum distance four and all-symbol locality, and (2) a counterexample to a published isomorphism criterion for fractional factorial designs. Since 17 December 2026 the repository also holds much smaller counterexamples to that criterion, down to 64 runs, an exhaustive check that it holds below that size, an explanation of the failure through Cayley graphs (with credit to earlier work in graph theory), and tests of three related published conjectures.

> **Read this first.** The mathematics in this repository (the statements, the proofs and the Lean code in `H11/` and `LIPM/`) was produced by an AI system, OpenAI Codex, working autonomously. The research process was designed and run by **Alistair David Bates Price**, who is not a mathematician and claims no authorship of the mathematics. A second AI system, Claude (Anthropic), compared the results with the literature, rebuilt the proofs from source, and wrote `Check.lean`, the programs in `checks/`, the two notes in `notes/` and this page.
>
> On 17 December 2026 Claude added the results of `notes/lipm-small-counterexamples.pdf` (section 2 below). Those are its own work, checked by the scripts in `checks/` and not formalised in Lean. The third version of that note, of the same day, records that the 64-run pair of sets was already known in the literature on Cayley graphs; see "What was already known" below.
>
> **No human specialist has reviewed any of it.** The proofs compile from source. The statements about novelty rest on a bounded literature search and are not a claim of priority.

## What is claimed

### 1. Exact maximum length at distance four (`H11/`)

Let `N(b, q)` be the largest length of a binary linear code with at most `b` redundant bits, minimum distance at least 4, in which every coordinate can be recovered from at most `q - 1` others (all-symbol locality `r = q - 1`; repair sets may overlap). With `N = 2^b`:

- if `8q >= N`: `N(b, q) = min(N/2, q + floor(N/4))`;
- if `8q < N`: `N(b, q) = max(j*q, floor((j+1)*(q + 2^(b-j)) / 3))`, where `j = floor(log2(N/q))`.

Lean: theorem `H11.exact_length` in `H11/Codes.lean`; the formula is `H11.bound` in `H11/Maximum.lean`.
Note: [`notes/h11-exact-length.pdf`](notes/h11-exact-length.pdf), also on the alphaXiv AI Track at <https://www.alphaxiv.org/abs/2612.exact-length-binary-codes-distance-four-locality>.

The first case, and the term `j*q`, correspond to constructions and bounds already in the literature. The second term, and the upper bound in the second case, appear to be new. The nearest prior work is Li, Yang, Rao and Fu, *On binary locally repairable codes with distance four*, Finite Fields Appl. 72 (2021) 101793, which leaves open the codes that miss the Cadambe-Mazumdar bound. Of the twelve such codes with locality at least four listed there, the formula shows that five have a strictly smaller optimal locality and seven are optimal.

### 2. The LIPM isomorphism criterion fails from 64 runs upwards (`checks/`, `LIPM/`)

Liu, Yang and Liu (J. Statist. Plann. Inference 141 (2011) 3055-3062) define the letter interaction pattern matrix (LIPM) of a regular two-level fractional factorial design and state that it determines the design up to isomorphism.

**Current note (17 December 2026):** [`notes/lipm-small-counterexamples.pdf`](notes/lipm-small-counterexamples.pdf), also on the alphaXiv AI Track at <https://www.alphaxiv.org/abs/2612.lipm-isomorphism-counterexample> (third version).

- **The statement fails at 64 runs.** Take as factors the 28 vectors `x` of `F_2^6` with `x1x2 + x3x4 + x5x6 = 1`, and the 28 vectors with `x1x2x3 + x1x4 + x2x5 + x3x6 = 1`. These are two regular `2^(28-22)` designs of resolution III with equivalent LIPMs, and they are not isomorphic. The 35 non-zero vectors at which each function is 0 give two `2^(35-29)` designs with the same property.
- **It holds below 64 runs.** No two non-isomorphic regular designs with at most 32 runs have equivalent LIPMs (all 1,371 such designs were enumerated). So 64 is the smallest run size at which the 2011 statement fails. Among 64-run designs there is no further pair with at most 15 or at least 48 factors; designs with 16 to 47 factors were not enumerated.
- **Thresholds for higher resolution.** No two non-isomorphic designs of resolution at least IV with at most 64 runs have equivalent LIPMs (538 designs), so 128 is the smallest run size for resolution IV. None of resolution at least V with at most 256 runs do (99 designs), so for resolution V the smallest run size is 512 or 1,024.
- **Every resolution.** Four mutually non-isomorphic 128-run designs of resolution IV with 28 factors share one LIPM (and four with 36 factors); two 1,024-run designs of resolution V; two 2,048-run designs of resolution VI; and the two 32,768-run designs of resolution VII of Chen and Lin (J. Statist. Plann. Inference 28 (1991) 95-98), which were used against the earlier letter pattern conjecture and turn out to have identical LIPMs as well. An elementary construction from the 64-run pair gives a pair of every resolution `R >= 3` (with astronomically many runs; of theoretical interest only).
- **Why.** The LIPM entry of two factors is equivalent to the weight enumerator of one coset of the defining contrast subgroup. When the dual code has few distinct weights, that enumerator carries almost no information. Equivalently, the LIPM records the numbers of walks between the neighbours of one vertex in the Cayley graph of the design (the graph on `F_2^m` in which `x` and `y` are joined when `x + y` is a factor). Designs with isomorphic Cayley graphs therefore have equivalent LIPMs.
- **What was already known.** Group theorists call a group a CI-group if subsets with isomorphic Cayley graphs are always related by an automorphism. The elementary abelian group of order 64 is not one (Nowitz, Discrete Math. 110 (1992) 223-228), and those of order at most 32 are (for orders 16 and 32: Conder and Li, European J. Combin. 19 (1998) 911-919). The two 28-element sets above are a known example: their common Cayley graph is the complement of the graph studied by Royle (J. Aust. Math. Soc. 85 (2008) 347-351), and Leopardi (arXiv:1705.04507) records that the Cayley graphs of these two bent functions are isomorphic. So the pair of sets is not new. What the note adds is the link to the 2011 criterion, which neither literature appears to have drawn, and the results listed here.
- **A second conjecture falls.** Lin and Sitter (J. Statist. Plann. Inference 138 (2008) 1085-1101) proposed an eigenvalue check that was conjectured to be sufficient for isomorphism. Its matrices are the slices of the LIPM, so the 64-run pair passes it.
- **A third, by a different mechanism.** Fontana and Guerra (arXiv:2409.20077) conjectured that a persistence diagram distinguishes non-isomorphic two-level orthogonal arrays. For regular designs, in a suitable coding of the levels, the diagram depends only on the rank-counting (Tutte) polynomial of the design, and two non-isomorphic 32-run designs with 10 factors have identical diagrams.
- **One that survives.** The delete-one-factor conjecture of Block and Mee (J. Quality Technology 37 (2005) 282-293) holds for every design with at most 32 runs, every 64-run design with at most 15 factors, and the 53,075 listed 128-run designs of resolution at least IV with at most 18 factors.

These results are checked by the three Python scripts described below. They are not formalised in Lean.

**Earlier note (16 December 2026):** [`notes/lipm-counterexample.pdf`](notes/lipm-counterexample.pdf). Two regular designs with 32 factors and 65,536 runs, both of resolution VIII, whose LIPMs agree entry for entry and which are not isomorphic. Their defining contrast subgroups are the Reed-Muller code RM(2,5) and the extended quadratic-residue code of length 32. Lean: theorems `LIPM.counterexample` and `LIPM.converse_false` in `LIPM/LipmConclusion.lean`.

> **Correction to the earlier note.** It says that its authors could not read Chen and Lin (1991) and repeats a description of the 1991 designs as `2^(31-15)`. The paper has `2^(31-16)` designs of resolution VII, and they are built from the same two codes, each with one coordinate deleted. The 65,536-run pair is therefore the 1991 pair with one factor added. Credit for that pair of codes in this setting belongs to Chen and Lin; what the earlier note adds is the observation that the pair contradicts the 2011 criterion, and the Lean proof.

The underlying mathematics is classical coding theory and known results on Cayley graphs. What appears not to have been recorded is that it contradicts the 2011 criterion, already at small run sizes. The LIPM remains a valid necessary condition for isomorphism.

## What is not claimed

- Priority. No earlier statement of either result was found in the searches described in the notes. A search that finds nothing is evidence only within the places searched.
- Importance. That is for specialists to judge.
- Human verification. The Lean kernel has checked the proofs. No person has refereed the definitions, the notes or the literature comparison.

## How to check it

### With Lean

You need [elan](https://github.com/leanprover/elan), about 8 GB of free disk and 8 GB of memory. The toolchain (`leanprover/lean4:v4.30.0`) and Mathlib (commit `c5ea00351c28e24afc9f0f84379aa41082b1188f`) are pinned.

```sh
lake exe cache get          # download prebuilt Mathlib (several minutes)
lake build LipmAuditReed    # about 5.5 GB of memory, half a minute
lake build LipmAuditResidue # about 5.5 GB of memory, half a minute
lake build                  # everything else, about a minute
```

The two `LipmAudit*` files each ask the Lean kernel to evaluate a traversal of all 65,535 non-zero words of a code. They are built one at a time above so that the build fits in 8 GB; with 12 GB or more, `lake build` alone is enough.

The last step compiles `Check.lean`, which prints:

```
'H11.exact_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'LIPM.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'LIPM.converse_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Release.hasCode_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three standard axioms of Lean with Mathlib. The sources contain no `sorry`, no added axiom and no `native_decide`.

### Without Lean

The programs in `checks/` were written independently of the Lean proofs.

```sh
python3 checks/lipm_small_counterexamples.py   # needs numpy; about 20 seconds
python3 checks/lipm_small_designs.py           # needs numpy and python-igraph; about 2 minutes
python3 checks/lipm_further_checks.py          # needs numpy; about 90 seconds
python3 checks/lipm_check.py     # needs numpy; about 3 seconds
python3 checks/h11_check.py      # needs numpy; about 10 seconds
gcc -O3 -o h11_exhaustive checks/h11_exhaustive.c && ./h11_exhaustive
gcc -O3 -o h11_bb checks/h11_branch_and_bound.c && ./h11_bb 3 6 60
```

- `lipm_small_counterexamples.py` rebuilds every example of the 17 December note (64, 128, 1,024, 2,048 and 32,768 runs), computes each LIPM entry exactly in two independent ways, compares the designs entry by entry, and evaluates a counting statistic that separates each pair, which proves that they are not isomorphic.
- `lipm_small_designs.py` reads the lists in `checks/data/` (every set of non-zero vectors of `F_2^5` up to equivalence, and every set of at most 15 non-zero vectors of `F_2^6`) and verifies that each list is complete, by adding up orbit lengths, and that no two listed designs have equivalent LIPMs. It does the same for the lists of all designs of resolution at least IV with at most 64 runs and of resolution at least V with at most 256 runs, where completeness is verified by testing that every one-factor extension of a listed design is isomorphic to a listed design.
- `lipm_further_checks.py` verifies the statements of the third version of the note: the identity that turns the LIPM into walk counts; an explicit, non-linear isomorphism between the Cayley graphs of the two 64-run designs, and that it carries one LIPM to the other; the matrices of the Lin-Sitter check; the construction for every resolution up to 20; the persistence diagrams (with GUDHI as a cross-check if it is installed); and the delete-one-factor test.
- `lipm_check.py` (earlier note) builds both codes from first principles and verifies the weight distribution, the equality of the two LIPMs at every entry, and the invariant that separates the designs (every four factors lie in a word of length eight in one design; 11,160 of the 35,960 four-sets do not in the other). It also checks the 31-factor variant described in the note.
- `h11_check.py` builds a code of the claimed length for every `b <= 10` and every `q` (2,046 cases) and verifies it from first principles; verifies seven explicit codes, including `[26,18,4]` with locality 4 and `[145,132,4]` with locality 16; and compares the formula with the construction of the 2021 paper.
- `h11_exhaustive.c` enumerates every admissible parity-check matrix for `b = 3, 4, 5` and confirms the formula for all 28 pairs `(b, q)`.
- `h11_branch_and_bound.c` confirms the formula, in both directions, for `b = 6` (all `q <= 7`) and, with `./h11_bb 7 7 25`, for `b = 7` with `q <= 8`. For `b = 7` and `9 <= q <= 15` it finds codes of the claimed length but does not finish excluding longer ones in that time.

These programs test the upper bound of result 1 only for `b <= 7`. For larger `b` it rests on the Lean proof.

## Layout

| Path | Contents | Written by |
|---|---|---|
| `H11/` | 12 Lean files, 2,120 lines: result 1 | Codex; unchanged |
| `LIPM/` | 20 Lean files, 1,418 lines: result 2 | Codex; unchanged |
| `Check.lean` | Axiom printout; the corollary `Release.hasCode_iff` (a code of length `n` exists exactly when `n <= N(b, q)`); evaluated cases, including the seventeen codes of the 2021 paper | Claude |
| `checks/` | Independent programs described above | Claude |
| `checks/data/` | Lists of designs used by `lipm_small_designs.py` and `lipm_further_checks.py` | Claude sub-agents; verified by the scripts |
| `notes/` | The three notes, as PDF and LaTeX | Claude |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Build configuration with pinned versions | Claude |
| `SHA256SUMS` | Hashes of the 32 Lean files in `H11/` and `LIPM/` | Claude |

## Provenance

- The Lean files in `H11/` and `LIPM/` are byte-for-byte copies from the private project repository at commit `f6cdc6c02c269d2715a06922d4c4a0a1e916b4f5` (16 December 2026). Their SHA-256 hashes, listed in `SHA256SUMS`, equal those in the project's own verification records. In that repository the modules are flat; here they are grouped into two Lake libraries and nothing else was changed.
- According to that repository's git history, the H11 files were last changed on 14 December 2026 and the LIPM files were committed on 15 December 2026.
- The project was developed on Windows with Lean 4.30.0 and Mathlib at the commit above. For this release the files were rebuilt from source on a clean Linux machine with the same pinned versions.
- The agent ran under a written mandate by Mr Price: an open-ended instruction to look for new mathematics, with proofs checked in Lean, adversarial self-review, and a label on every result that its priority is unresolved. The mandate names no topic; the agent chose both problems. The Codex configuration on his machine names the model GPT-6.3 Astra; the project files do not record it.
- The literature comparison, the checks, the first two notes and this page were produced on 16 December 2026 by Claude Fable 5.2.
- The results of the 17 December note were found by Claude Fable 5.2 on 16 and 17 December 2026, while checking the first LIPM note against Chen and Lin (1991), which Mr Price supplied. The 64-run pair was first found by an automated search run by a Claude Opus sub-agent, and was then identified and verified by Claude Fable 5.2. The lists in `checks/data/` were produced by other Claude Opus sub-agents.
- The third version of that note was written on 17 December 2026, after a literature search by a Claude Opus sub-agent found the work on Cayley graphs cited above. The second version, published earlier the same day, did not mention it.

## Licence

No licence has been chosen yet, so all rights are reserved by the repository owner for now. You are welcome to read, build and check everything here.

## Corrections

If you find an error, or know of earlier work that contains either result, please open an issue.
