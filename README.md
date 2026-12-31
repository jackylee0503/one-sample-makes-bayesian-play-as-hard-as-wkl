# One sample makes Bayesian play as hard as weak Kőnig's lemma: Lean 4 code

![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-blue)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-green.svg)](LICENSE)

This is the Lean 4 and Mathlib code for the paper *One sample makes Bayesian play as hard as weak Kőnig's lemma*
(Paper 4 of the series below). The paper is in [`manuscript/`](manuscript/paper.pdf).

Two players repeat matching pennies forever. Each has a prior that mixes three things: the opponent's actual
strategy, noise, and a belief program that predicts the opponent's next move. Can an algorithm read the two
programs and compute strategies that are optimal for both players after every history, up to a small error?

- If the programs do not sample the strategies, yes, for every positive error.
- If a program may draw one sample of the strategies at each history, only from play at that history or an earlier
  one, no. For every small enough error the task is then exactly as hard as finding an infinite path through an
  arbitrary infinite binary tree (weak Kőnig's lemma, `WKL`). More samples, samples at later histories, more
  players and other games do not make it harder.

## How to read this

[`Paper/`](Paper/) follows the paper: one file for each section, with the statements in the order of the paper
and under its numbers. These files are short. Start with [`Paper/Section2.lean`](Paper/Section2.lean) for the
definitions and [`Paper/Section1.lean`](Paper/Section1.lean) for the main theorems. A reader who trusts Lean has
to read only the statements and the definitions, not the proofs.

[`Library/`](Library/) has the long proofs. The theorem names in the paper's table "What was checked by
machine" are the names in this folder.

| Paper | Statement | Lean, in `Paper/` |
|---|---|---|
| Section 1 | Theorem 1.2, no samples | [`Section1.lean`](Paper/Section1.lean): `theorem_1_2` |
| | Theorem 1.3, one sample | `theorem_1_3`, and `theorem_1_3_a`, `theorem_1_3_b` for the parts |
| | the threshold between BR_0 and BR_1 ("In short") | `in_short_zero`, `in_short_positive` |
| | Corollary 1.4 | `corollary_1_4`, `corollary_1_4_algorithm` |
| Section 2 | the setting, Definitions 2.1 to 2.6 | [`Section2.lean`](Paper/Section2.lean): a table of the definitions, and `Standard`, `SampleFree`, `Causal` |
| | Proposition 2.3, Lemma 2.5 | `proposition_2_3_a` to `_d`, `lemma_2_5_a` to `_c` |
| Section 3 | Definition 3.1, Lemma 3.2, Proposition 3.3 | [`Section3.lean`](Paper/Section3.lean): `IsLambdaSolution`, `lemma_3_2`, `proposition_3_3_exact`, `proposition_3_3` |
| Section 4 | Propositions 4.1 and 4.3, Lemma 4.2 | [`Section4.lean`](Paper/Section4.lean): `proposition_4_1`, `lemma_4_2`, `proposition_4_3` |
| Section 5 | Lemma 5.1, Proposition 5.3 | [`Section5.lean`](Paper/Section5.lean): `lemma_5_1`, `proposition_5_3` |
| | Lemma 5.2 | `lemma_5_2_finite`, `lemma_5_2_list` (see "What is not here") |
| Section 6 | Table 2, row by row | [`Section6.lean`](Paper/Section6.lean): `table_2_alpha`, `_beta`, `_off_spine`, `_terminal`, `_level`, `_left` |
| | Lemmas 6.1 to 6.8, Proposition 6.9 | `lemma_6_1` to `lemma_6_8`, `proposition_6_9` |
| Appendix A | the proof of Proposition 4.3 | in `Library/` |
| Appendix B | Proposition B.1 | [`AppendixB.lean`](Paper/AppendixB.lean): `proposition_B_1` |

The number ε₀ of Theorem 1.3 is `eps0 = 1/128` here.

## Build and check

```sh
lake exe cache get          # downloads the compiled Mathlib
lake build                  # checks every file
lake env lean Verify.lean   # checks the axioms
```

Lean is `v4.36.0` and Mathlib is the tag `v4.36.0`. Once Mathlib is there, the build takes a few minutes.

[`Verify.lean`](Verify.lean) goes through every theorem in `Paper/` and every name in the paper's table, 103 names
in all. It stops with an error if one of them uses an axiom other than `propext`, `Classical.choice` and
`Quot.sound`, the three standard ones. So it would also find a `sorry`.

## What is not here

- **Lemma 5.2** says that an algorithm can notice that a profile is not optimal. Lean has the two facts from which
  Appendix C of the paper puts this algorithm together, not the algorithm itself.
- **Lemma 4.2** is about a list in which the same number may stand at several places. The paper's list has every
  number once. Appendix C of the paper explains the step.
- **The remarks** on optimality at the start of the game alone (Section 1) and the questions of Section 7 were not
  checked in Lean.

## The series

| # | Title | Lean code |
|---|---|---|
| 1, 2 | Two papers on a computable grain of truth | [computable-grain-of-truth](https://github.com/jackylee0503/computable-grain-of-truth) |
| 3 | An opponent who reads your probabilities forces exact mixing | [an-opponent-who-reads-your-probabilities-forces-exact-mixing](https://github.com/jackylee0503/an-opponent-who-reads-your-probabilities-forces-exact-mixing) |
| 4 | One sample makes Bayesian play as hard as weak Kőnig's lemma | this repository |
| 5 | In preparation | not public yet |

Some comments in `Library/` speak of working files that are not in this repository.

## How this was made

The Lean proofs, the files in `Paper/`, this README and the text of the paper were produced by commercial
large-language-model agents, in a harness that the author designed and built. The reviews of the paper were also
runs of such models, not human referees.

The author chose the question. The author's mathematical contribution is limited to two proof ideas, both written
together with a language model; one of them, the one-sample relay, is a starting point of the lower bound. The
author has not checked every proof. For their correctness the paper relies on Lean.

## License

Apache 2.0, see [LICENSE](LICENSE). © 2026 Junwoo Lee.
