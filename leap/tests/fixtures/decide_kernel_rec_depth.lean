/-! When the kernel refuses `decide +kernel`'s proof and the elaborator's own reduction, made to explain that, stops at
`maxRecDepth`, the error is the kernel's. -/

def loopNat : Nat → Nat
  | 0 => 0
  | n + 1 => loopNat n + 1

set_option maxRecDepth 40 in
/--
error: (kernel) application type mismatch
  id (Eq.refl true)
argument has type
  true = true
but function has type
  decide (loopNat 100 = 101) = true → decide (loopNat 100 = 101) = true
-/
#guard_msgs in
example : loopNat 100 = 101 := by decide +kernel

-- With the depth to reduce the instance, the error says what it is.
/--
error: Tactic `decide` proved that the proposition
  loopNat 5 = 6
is false
-/
#guard_msgs in
example : loopNat 5 = 6 := by decide +kernel

-- The limit reached is not left for what comes next.
set_option maxRecDepth 40 in
theorem afterRefusal : loopNat 2 = 2 := by
  fail_if_success
    have : loopNat 100 = 101 := by decide +kernel
  decide
