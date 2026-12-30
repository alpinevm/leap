/-! Matches that are stuck on each other are reduced once each: `Nat.sub`'s, one in the other's discriminant, are
compared while the literals' instances are still metavariables. -/

theorem nestedSub (n : Nat) (p : Nat → Prop) (h : ∀ x, p x) : p (n - 17 - 19) :=
  h (n - 10 - 1 - 3 - 3 - 10 - 1 - 3 - 3 - 2)

set_option maxHeartbeats 20000 in
theorem nestedSubBudget (n : Nat) (p : Nat → Prop) (h : ∀ x, p x) : p (n - 11 - 13) :=
  h (n - 10 - 1 - 3 - 3 - 4 - 3)
