import Sweep
namespace Sweep
-- This is the only native decision. Its compiler trust is reported separately.
set_option maxRecDepth 8000 in
def report := let r := run 9; (r.2.reverse, unresolved r.1)
theorem trajectory : report = (expected,0) := by native_decide
theorem last_zero (r : State × List Nat) (h : (r.2.reverse, unresolved r.1) = (expected,0)) :
    unresolved r.1 = 0 := (Prod.mk.inj h).2
theorem nine : unresolved (run 9).1 = 0 := last_zero (run 9) trajectory
#print axioms trajectory
#print axioms nine
end Sweep
