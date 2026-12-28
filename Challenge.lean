/-
Copyright (c) 2026 Guillaume Baud and the Left to Solve contributors, Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source of `Robot` to `Guarantees`: @thatoneguy006, problem e-byz-line-search of Left to Solve,
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/e-byz-line-search.lean (December 2026).
Changes by Valentin Strach (28 December 2026): another namespace, new comments, `Calm` and `Evacuates`.
-/
module

public import Mathlib

/-!
# Three robots, one liar: no strategy beats ratio 6

The model and the three statements, with `sorry`. The model is the same, word for word, as in
`ThreeRobots/Statement.lean`; it is repeated here so that this file depends on Mathlib only. The proofs are in
`ThreeRobots/Main.lean`.

## The model

Three robots start at the origin of the real line and move at speed at most one. A robot
standing on the target detects it, and every report reaches the others at once. One robot may be faulty:
it moves as planned but its reports are arbitrary. This is enough for a lower bound.

The motion and communication model is that of arXiv:1611.08209, see also Section 4 of arXiv:2605.08355.
-/

@[expose] public section

namespace ThreeRobots

/-- The robots. -/
abbrev Robot := Fin 3
/-- `h i t`: robot `i` reports the target at time `t`. -/
abbrev History := Robot → ℝ → Prop
/-- `p h i t`: position at time `t` of robot `i` when the reports are `h`. -/
abbrev Plan := History → Robot → ℝ → ℝ

/-- Histories agree on observations strictly before time `t`. -/
def SameBefore (h g : History) (t : ℝ) : Prop :=
  ∀ i s, 0 ≤ s → s < t → (h i s ↔ g i s)

/-- All reliable robots give the true detection bit at their current location.
The bit of the faulty robot `b` is unrestricted. -/
def Possible (p : Plan) (x : ℝ) (b : Robot) (h : History) (T : ℝ) : Prop :=
  ∀ i, i ≠ b → ∀ s, 0 ≤ s → s ≤ T → (h i s ↔ p h i s = x)

/-- Deterministic online motion at speed at most one. Any behaviour of the
faulty robot can actually be played against the protocol. -/
def Protocol (p : Plan) : Prop :=
  (∀ h i, p h i 0 = 0) ∧
  (∀ h i s t, 0 ≤ s → s ≤ t → |p h i t - p h i s| ≤ t - s) ∧
  (∀ h g t, 0 ≤ t → SameBefore h g t → ∀ i, p h i t = p g i t) ∧
  ∀ x : ℝ, 1 ≤ |x| → ∀ (b : Robot) (lies : ℝ → Prop) (T : ℝ), 0 ≤ T →
    ∃ h : History, Possible p x b h T ∧ ∀ s, 0 ≤ s → s ≤ T → (h b s ↔ lies s)

/-- The reports identify the target by the competitive deadline `R * |x|`,
even if the other explanation has a different faulty robot. -/
def Guarantees (p : Plan) (R : ℝ) : Prop :=
  ∀ x y : ℝ, 1 ≤ |x| → 1 ≤ |y| → ∀ b c h,
    Possible p x b h (R * |x|) → Possible p y c h (R * |x|) → x = y

/-- Like `Protocol`, but only a silent faulty robot has to be playable. -/
def Calm (p : Plan) : Prop :=
  (∀ h i, p h i 0 = 0) ∧
  (∀ h i s t, 0 ≤ s → s ≤ t → |p h i t - p h i s| ≤ t - s) ∧
  (∀ h g t, 0 ≤ t → SameBefore h g t → ∀ i, p h i t = p g i t) ∧
  ∀ x : ℝ, 1 ≤ |x| → ∀ (b : Robot) (T : ℝ), 0 ≤ T →
    ∃ h : History, Possible p x b h T ∧ ∀ s, 0 ≤ s → s ≤ T → ¬ h b s

/-- Evacuation with one crash fault: when the faulty robot stays silent, both reliable
robots stand on the target at some time before the deadline. -/
def Evacuates (p : Plan) (R : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ |x| → ∀ b h, Possible p x b h (R*|x|) →
    (∀ s, 0 ≤ s → s ≤ R*|x| → ¬ h b s) → ∀ j, j ≠ b → ∃ t, 0 ≤ t ∧ t ≤ R*|x| ∧ p h j t = x

/-- Byzantine search: if the target is always identified by time `R * |x|`, then `6 ≤ R`. -/
theorem six : ∀ (p : Plan) (R : ℝ), Protocol p → 0 ≤ R → Guarantees p R → 6 ≤ R := by
  sorry

/-- The same bound when only a silent faulty robot has to be playable. -/
theorem six_weak : ∀ (p : Plan) (R : ℝ), Calm p → 0 ≤ R → Guarantees p R → 6 ≤ R := by
  sorry

/-- Evacuation of three robots, one of which may stay silent: the ratio is at least 6. -/
theorem six_evacuation : ∀ (p : Plan) (R : ℝ), Calm p → Evacuates p R → 6 ≤ R := by
  sorry

end ThreeRobots
