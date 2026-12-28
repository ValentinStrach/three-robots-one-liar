# Three robots, one liar: no strategy beats ratio 6

28 December 2026. Not peer reviewed. Text and Lean code written by Claude Opus 5.6 (Anthropic); direction by Valentin Strach. The proof starts from that of @thatoneguy006 [5] and keeps its structure.

## The problem

Three robots start at the origin of the real line and move at speed at most 1. A target sits at an unknown point x with |x| ≥ 1. A robot standing on the target detects it, and every report reaches all robots at once. One robot, nobody knows which, may be faulty: it may stay silent or report a target where there is none. A strategy has ratio R if the reports identify the target by time R|x|, for every x and every behaviour of the faulty robot.

| Year | Authors | Bound on the best ratio |
|---|---|---|
| 2016 | Czyzowicz, Georgiou, Kranakis, Krizanc, Narayanan, Opatrny, Shende [1] | at least 3.93 |
| 2018 | Kupavskii, Welzl [2] | at least 5.23 |
| 2021 | Czyzowicz, Killick, Kranakis, Stachowiak [3, 4] | at most 7.437 |
| December 2026 | @thatoneguy006, with Codex, in Lean [5] | at least 5.5 |

**Theorem.** The ratio of every strategy is at least 6. The same bound holds for evacuation: one of the three robots may stay silent, never lies, and both other robots must reach the target.

The rest of this note proves the theorem. Suppose that some strategy has ratio R < 6.

## 1. Silent paths

Let fᵢ(t) be the position of robot i at time t when nobody has reported anything. If the faulty robot b stays silent, both other robots must report x by time R|x|. Indeed, if one of them reports nothing, only the other one, i, may have reported x. Everything seen so far then also fits a liar i and a target too far away to have been reached. In the evacuation problem this holds by definition.

**Lemma 1.** Let i ≠ j and 0 ≤ u ≤ 6|x|. If neither fᵢ nor fⱼ has met x before time u, then |fⱼ(u) − x| ≤ 6|x| − u.

*Proof.* Put the target at x and let the third robot be faulty and silent. No report is made before time u, so robot j is at fⱼ(u) at time u. It must be at x by time 6|x|. ∎

With u = 6|x|, the lemma also shows that fᵢ or fⱼ meets x by time 6|x|.

## 2. Delays

A path f has *delay a from radius r* if t ≥ |f(t)| + 2a whenever |f(t)| ≥ r. Every path has delay 0.

**Lemma 2.** Let x ≥ 1, let f have delay a from radius x, and let z = ±x. Suppose that f has visited −z by time u, has not met z before time u, and that f(u) has the sign of z. Then there is y ≥ x such that

a + y ≤ (u − |f(u)|)/2,

and from every radius greater than y, f has delay (u − |f(u)|)/2, hence also a + y.

*Proof.* Take z = x. Let −y be the leftmost point reached before time u, at time r. Then y ≥ x, so r ≥ y + 2a. From −y to f(u) the robot needs time y + f(u), so u ≥ 2y + 2a + f(u). Before time u the path stays in [−y, x], within radius y. After time u, t − |f(t)| cannot decrease, because the speed is at most 1. ∎

## 3. Two cases

Fix x ≥ 1 and look at the silent paths at time 26x/5.

**Case A: some robot has visited both x and −x.** Let u ≤ 26x/5 be the time when it has first done so. Lemma 2 with |f(u)| = x gives a + y ≤ 21x/10.

**Case B: no robot has.** Then two robots have visited the same point −z, with z = ±x, and neither has visited z:

- if each robot has visited one of the two points, two of them have visited the same one;
- if robot i has visited neither, suppose fᵢ(26x/5) ≥ 0, the other case being symmetric. If another robot had not visited −x either, Lemma 1 would give |fᵢ(26x/5) + x| ≤ 4x/5, hence fᵢ(26x/5) < 0. So both other robots have visited −x.

Let u be the first time when one of these two robots meets z. Then 26x/5 < u ≤ 6x. Put k = (u/x − 1)/2, so that 21/10 ≤ k ≤ 5/2. Let i be the robot that meets z at time u, and j the other one. By Lemma 1, |fⱼ(u) − z| ≤ 6x − u < x, so fⱼ(u) has the sign of z and |fⱼ(u)| ≥ u − 5x. Also |fⱼ(u)| ≤ x. Lemma 2 gives radii yᵢ, yⱼ ≥ x with

- aᵢ + yᵢ ≤ kx and aⱼ + yⱼ ≤ 5x/2;
- delay at least kx for both robots, from every radius greater than yᵢ and yⱼ respectively.

In [5] both robots are observed at one fixed time instead. Following them up to time u is what improves the constant.

## 4. The product of the delays

Consider the quantity P = a₁a₂a₃/x³, where aᵢ is a delay of robot i from radius x and aᵢ ≤ 3x. It is at most 27. We show that x can be replaced by a larger radius with P multiplied by more than a fixed constant greater than 1, which is absurd after enough steps.

By the inequality of arithmetic and geometric means, 256 a y³ ≤ 27 (a + y)⁴. So replacing the delay a by a + y and x by y, when a + y ≤ Kx, multiplies P by

(a + y)/a · (x/y)³ ≥ 256/(27K³).

- **Case A**, K = 21/10: the factor is at least 256/(27 · 9.261) > 1.02.
- **Case B, yⱼ ≤ yᵢ.** Take the radius yᵢ and K = k. The delay of j goes from aⱼ ≤ 5x/2 − yⱼ ≤ 3x/2 to kx, a factor of at least 2k/3. In total the factor is at least 512/(81k²) ≥ 2048/2025 > 1.01.
- **Case B, yⱼ > yᵢ.** Take the radius yⱼ and K = 5/2. The delay of i goes from aᵢ ≤ (k − 1)x to kx, a factor k/(k − 1) ≥ 5/3. In total the factor is again at least 2048/2025.

Two details remain. Delays may be 0, so P is computed with aᵢ + x/1000 instead of aᵢ; it is then at most 64. Lemma 2 needs a radius greater than y, so we take 1.001y. The margins above absorb both changes, and each step still multiplies P by at least 1.001; these exact inequalities are checked in Lean. After n steps, (1 + n/1000)P ≤ 64. At the start, x = 1 and the delays are 0, so P = 10⁻⁹, and n = 10¹⁴ gives a contradiction. ∎

## 5. Limit of the method

With a general ratio ρ = 2K + 1, the critical factor in case B is 256/(27K²(K − 1)). It equals 1 for K²(K − 1) = 256/27, that is ρ ≈ 6.015. So this argument cannot reach 6.02. This last remark is not formalised.

## 6. Checks

The theorem is proved in Lean 4 with Mathlib: `ThreeRobots.six` for the search, `ThreeRobots.six_weak` when the faulty robot can only be assumed silent, `ThreeRobots.six_evacuation` for evacuation.

In a search on 28 December 2026 we found no lower bound above 5.23 older than [5]. We could not read the thesis of R. Killick nor the journal version of [3]. No specialist has been consulted.

## References

1. J. Czyzowicz, K. Georgiou, E. Kranakis, D. Krizanc, L. Narayanan, J. Opatrny, S. Shende, Search on a Line by Byzantine Robots, https://arxiv.org/abs/1611.08209.
2. A. Kupavskii, E. Welzl, Lower Bounds for Searching Robots, some Faulty, https://arxiv.org/abs/1707.05077.
3. J. Czyzowicz, R. Killick, E. Kranakis, G. Stachowiak, Search and evacuation with a near majority of faulty agents, ACDA 2021.
4. Full version of [3], https://arxiv.org/abs/2605.08355.
5. @thatoneguy006, with Codex (model gpt-6), Lean proof for the problem e-byz-line-search, Left to Solve, sent on 23 December and accepted on 28 December 2026, https://lefttosolve.com/p/e-byz-line-search.
