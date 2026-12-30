/-! `rename e => h` elaborates `e` in a state it goes back from (`withoutModifyingState`): the instances of `e`'s holes
that are still pending then are not the proof's. -/

theorem renameLt (a b : Nat) (h : a < b) : a < b := by
  rename (_ < _) => h'
  exact h'

theorem renameLast (a b : Nat) (_h : a < b) (h : a + 0 < b) : a + 0 < b := by
  rename (_ < _) => h'
  exact h'

theorem renameInBranch (a b : Nat) (h : a < b) (p : Nat → Prop) (hp : p (a + b)) : a < b ∧ p (a + b) := by
  constructor
  · rename (_ < _) => h'
    exact h'
  · rename (p (_ + _)) => h'
    exact h'

theorem renameFails (a : Nat) (h : a = 3) : a = 3 := by
  fail_if_success rename (_ < _) => h'
  first
    | rename (_ < _) => h'
    | rename (_ = _) => h'
  exact h'
