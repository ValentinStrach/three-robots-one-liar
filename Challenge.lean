/-
Copyright (c) 2026 Valentin Strach. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ThreeRobots.Statement

/-!
# Three robots, one liar: no strategy beats ratio 6

The statements only. The definitions are in `ThreeRobots/Statement.lean`, the proofs in `ThreeRobots/Main.lean`.
-/

@[expose] public section

namespace ThreeRobots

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
