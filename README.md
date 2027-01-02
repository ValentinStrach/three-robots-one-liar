# Three robots, one liar: no strategy beats ratio 6

Three robots leave the same point of a line, at speed at most 1, and look for a target at an unknown distance d ≥ 1. They share every report at once, but one of them, nobody knows which, may stay silent or lie. How long, compared with d, before the position of the target is certain?

**Theorem.** In the worst case, every strategy needs at least 6 times the distance of the target. The same bound holds for evacuation, when one robot may stay silent and both others must reach the target.

The best known strategy needs about 7.437 times the distance (Czyzowicz, Killick, Kranakis and Stachowiak, 2021, [arXiv:2605.08355](https://arxiv.org/abs/2605.08355)), so the best ratio lies between 6 and 7.437. It remains open.

**What is not ours.** The method comes from Kupavskii and Welzl ([arXiv:1707.05077](https://arxiv.org/abs/1707.05077)), who proved the bound 5.23 in 2018. The GitHub account thatoneguy006, with Codex, then proved 5.5 in Lean ([Left to Solve](https://lefttosolve.com/p/e-byz-line-search), December 2026). We start from that proof: the formal model, the structure and several lemmas are kept.

**What this repository adds.** The step from 5.5 to 6, a weaker hypothesis on the strategy, and the evacuation problem. We found no higher bound in the literature we searched (28 December 2026), which does not prove that there is none. We do not claim priority.

| Result | Lean |
|---|---|
| Search with one faulty robot: ratio at least 6 | `ThreeRobots.six` |
| The same, for a weaker hypothesis on the strategy (see below) | `ThreeRobots.six_weak` |
| Evacuation with one silent robot: ratio at least 6 | `ThreeRobots.six_evacuation` |

In `six_weak`, silence only limits which faulty behaviour the plan must be able to realise: for every faulty robot and every time, some history must be possible in which that robot has said nothing. The identification guarantee still covers all possible histories, including those in which the faulty robot lies. So this is not a search bound for a model where the faulty robot can only stay silent.

The Lean theorems are registered with Palomar ([PALOMAR-2027-01-02-000065](https://palomar-registry.org/entry?id=PALOMAR-2027-01-02-000065&version=1), version 1, commit 3fbe1b0); this is a mechanical check, not a human review.

A proof by hand is in `note/note.md`. A preprint ([alphaXiv:2612.three-robots-one-faulty](https://www.alphaxiv.org/abs/2612.three-robots-one-faulty), https://doi.org/10.83249/thrj-rt20; alphaXiv AI Track, not peer reviewed) carries the same argument to its limit, about 6.0154, on paper only: Lean proves 6. Not peer reviewed. No external human review, and no review of the Lean statements by a separate AI system so far.

## Build

```
lake exe cache get
lake build
```

`ThreeRobots/Statement.lean` contains the model, `Challenge.lean` the same model and the three statements with `sorry`, for comparison, and `Solution.lean` their proofs. There is no other `sorry`.

Lean 4.36.0, Mathlib v4.36.0. Axioms: propext, Classical.choice, Quot.sound (`lake_build_axioms.txt`).

## Contributions

Valentin Strach directed the work and decided what to publish. Claude Opus 5.6 (Anthropic) found the improvement and wrote the Lean code that is new, and the texts. thatoneguy006 has not been contacted.

An article in French, with a simulator: [progresser-en-maths.com](https://progresser-en-maths.com/trois-robots-dont-un-menteur/). Licence: Apache 2.0, as for the reused files.

Archive, all versions: https://doi.org/10.5281/zenodo.25722025 (version 1.0.0: https://doi.org/10.5281/zenodo.25722026).
