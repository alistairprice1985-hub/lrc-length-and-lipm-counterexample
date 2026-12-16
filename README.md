# Two machine-checked results from an autonomous AI research run

Lean 4 proofs of (1) the exact maximum length of binary linear codes with minimum distance four and all-symbol locality, and (2) a counterexample to a published isomorphism criterion for fractional factorial designs.

> **Read this first.** The mathematics in this repository (the statements, the proofs and the Lean code in `H11/` and `LIPM/`) was produced by an AI system, OpenAI Codex, working autonomously. The research process was designed and run by **Alistair David Bates Price**, who is not a mathematician and claims no authorship of the mathematics. A second AI system, Claude (Anthropic), compared the results with the literature, rebuilt the proofs from source, and wrote `Check.lean`, the programs in `checks/`, the two notes in `notes/` and this page.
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

### 2. A counterexample to the LIPM isomorphism criterion (`LIPM/`)

Liu, Yang and Liu (J. Statist. Plann. Inference 141 (2011) 3055-3062) define the letter interaction pattern matrix (LIPM) of a regular two-level fractional factorial design and state that it determines the design up to isomorphism. This repository contains two regular designs with 32 factors and 65,536 runs, both of resolution VIII, whose LIPMs agree entry for entry and which are not isomorphic. Their defining contrast subgroups are the Reed-Muller code RM(2,5) and the extended quadratic-residue code of length 32.

Lean: theorems `LIPM.counterexample` and `LIPM.converse_false` in `LIPM/LipmConclusion.lean`.
Note: [`notes/lipm-counterexample.pdf`](notes/lipm-counterexample.pdf), also on the alphaXiv AI Track at <https://www.alphaxiv.org/abs/2612.lipm-isomorphism-counterexample>.

The underlying mathematics is classical coding theory. What appears not to have been recorded is that it contradicts the 2011 criterion. The LIPM remains a valid necessary condition, and the example says nothing about designs of small run size.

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
python3 checks/lipm_check.py     # needs numpy; about 3 seconds
python3 checks/h11_check.py      # needs numpy; about 10 seconds
gcc -O3 -o h11_exhaustive checks/h11_exhaustive.c && ./h11_exhaustive
gcc -O3 -o h11_bb checks/h11_branch_and_bound.c && ./h11_bb 3 6 60
```

- `lipm_check.py` builds both codes from first principles and verifies the weight distribution, the equality of the two LIPMs at every entry, and the invariant that separates the designs (every four factors lie in a word of length eight in one design; 11,160 of the 35,960 four-sets do not in the other). It also checks the 31-factor variant described in the note.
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
| `notes/` | The two notes, as PDF and LaTeX | Claude |
| `lakefile.toml`, `lean-toolchain`, `lake-manifest.json` | Build configuration with pinned versions | Claude |
| `SHA256SUMS` | Hashes of the 32 Lean files in `H11/` and `LIPM/` | Claude |

## Provenance

- The Lean files in `H11/` and `LIPM/` are byte-for-byte copies from the private project repository at commit `f6cdc6c02c269d2715a06922d4c4a0a1e916b4f5` (16 December 2026). Their SHA-256 hashes, listed in `SHA256SUMS`, equal those in the project's own verification records. In that repository the modules are flat; here they are grouped into two Lake libraries and nothing else was changed.
- According to that repository's git history, the H11 files were last changed on 14 December 2026 and the LIPM files were committed on 15 December 2026.
- The project was developed on Windows with Lean 4.30.0 and Mathlib at the commit above. For this release the files were rebuilt from source on a clean Linux machine with the same pinned versions.
- The agent ran under a written mandate by Mr Price: an open-ended instruction to look for new mathematics, with proofs checked in Lean, adversarial self-review, and a label on every result that its priority is unresolved. The mandate names no topic; the agent chose both problems. The Codex configuration on his machine names the model GPT-6.3 Astra; the project files do not record it.
- The literature comparison, the checks, the notes and this page were produced on 16 December 2026 by Claude Fable 5.2.

## Licence

No licence has been chosen yet, so all rights are reserved by the repository owner for now. You are welcome to read, build and check everything here.

## Corrections

If you find an error, or know of earlier work that contains either result, please open an issue.
