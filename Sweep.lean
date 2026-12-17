import Sixth
/-! A synchronous one-sided enclosure check. No candidate data or recorded
trajectories are inputs. Bits certify that a deviation cannot be positive
(true direction) or negative (false direction). -/
namespace Sweep
abbrev size : Nat := 720720
def core (j : Nat) : Bool := j%6 == 1 || j%6 == 5
def off (i : Nat) : Bool := i%4 == 0 || i%9 == 0
def factor (i : Nat) := (if i%2 == 0 then 2 else 1) * (if i%3 == 0 then 3 else 1)
def addr (i : Nat) := i / factor i
def orient (i : Nat) (b : Bool) := if factor i == 2 || factor i == 3 then !b else b
def recording := Sixth.reference.toUTF8
def target (j : Nat) : Int :=
  let c := recording[j]?.getD 48
  if c == 43 then 1 else if c == 45 then -1 else 0

abbrev State := Array (Bool × Bool)
def known (a : State) (j : Nat) (b : Bool) : Bool :=
  let u := a[j]?.getD (false,false)
  if b then u.1 else u.2
def start : State := Array.ofFn fun j : Fin size =>
  if core j.val then (target j.val == 1,target j.val == -1) else (true,true)

def covered (a : State) (b : Bool) (i : Nat) : Bool :=
  off i || known a (addr i) (orient i b)

def row (a : State) (i : Nat) (b : Bool) (d : Nat) : Bool :=
  (List.range (d-1)).all fun k =>
    covered a (!b) ((i + (k+1)*(size/d)) % size)

def ds : List Nat := [7,8,9,10,11,12,13,15]
def force (a : State) (j : Nat) (b : Bool) : Bool :=
  known a j b || [1,2,3,6].any fun t =>
    let i := t*j
    i < size && !off i && addr i == j && ds.any (row a i (orient i b))

def next (a : State) : State := Array.ofFn fun j : Fin size =>
  if core j.val then (force a j.val true,force a j.val false) else (true,true)

def unresolved (a : State) :=
  ((List.range size).filter fun j => !(known a j true && known a j false)).length

def go (seed : State) (update : State → State) : Nat → State × List Nat
  | 0 => (seed, [unresolved seed])
  | n+1 =>
    let old := go seed update n
    let new := update old.1
    (new, unresolved new :: old.2)

def run := go start next

theorem invariant (P : State → Prop) (seed : State) (update : State → State)
    (init : P seed) (step : ∀ a, P a → P (update a)) (n : Nat) :
    P (go seed update n).1 := by
  induction n with
  | zero => exact init
  | succ n ih => exact step _ ih

def counts := (run 9).2.reverse
def expected : List Nat :=
  [240240,219715,202471,179654,143767,93479,40411,7141,189,0]

theorem closed (a : State) (h : unresolved a = 0) (j : Nat) (hj : j < size) :
    known a j true = true ∧ known a j false = true := by
  have z := List.length_eq_zero_iff.mp h
  apply Classical.byContradiction
  intro bad
  have m : j ∈ (List.range size).filter (fun i => !(known a i true && known a i false)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj, by cases h₁ : known a j true <;> cases h₂ : known a j false <;> simp_all⟩
  rw [z] at m
  simp at m
end Sweep
