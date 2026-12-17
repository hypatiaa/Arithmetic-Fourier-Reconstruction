import Mask

namespace FVLT.Stability
noncomputable section

abbrev Block := Fin 12 → ℂ

/-- Coordinates in order P0..P5, D0..D2, T0,T1,Q0. -/
def measure (y : Block) : Block :=
  ![y 0 + y 6, y 1 + y 7, y 2 + y 8, y 3 + y 9, y 4 + y 10, y 5 + y 11,
    y 0 + y 3, y 1 + y 4, y 2 + y 5, y 0 + y 2, y 1 + y 3, y 0 + y 4 + y 8]

def decode (a : Block) : Block :=
  let u := a 11 - a 7 + a 10 - a 6 - a 2 + a 9
  let v := a 10 - a 6 + u
  let w := a 9 - u
  let d := a 6 - u
  let e := a 7 - v
  let f := a 8 - w
  ![u,v,w,d,e,f,a 0 - u,a 1 - v,a 2 - w,a 3 - d,a 4 - e,a 5 - f]

theorem inverse (y : Block) : decode (measure y) = y := by
  funext i
  fin_cases i <;> simp [measure, decode] <;> ring

theorem decode_sub (a b : Block) : decode (a - b) = decode a - decode b := by
  funext i
  fin_cases i <;> simp [decode] <;> ring

def cost : Fin 12 → ℝ := ![6,8,7,7,9,8,7,9,8,8,10,9]

private theorem plus {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x + y‖ ≤ r + s := (norm_add_le _ _).trans (add_le_add hx hy)

private theorem minus {x y : ℂ} {r s : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ s) :
    ‖x - y‖ ≤ r + s := (norm_sub_le _ _).trans (add_le_add hx hy)

theorem coordinate_bound (a : Block) {ε : ℝ} (h : ∀ i, ‖a i‖ ≤ ε) (i : Fin 12) :
    ‖decode a i‖ ≤ cost i * ε := by
  have u := plus (minus (minus (plus (minus (h 11) (h 7)) (h 10)) (h 6)) (h 2)) (h 9)
  have v := plus (minus (h 10) (h 6)) u
  have w := minus (h 9) u
  have d := minus (h 6) u
  have e := minus (h 7) v
  have f := minus (h 8) w
  fin_cases i
  · exact u.trans (by change _ ≤ 6 * ε; linarith only [])
  · exact v.trans (by change _ ≤ 8 * ε; linarith only [])
  · exact w.trans (by change _ ≤ 7 * ε; linarith only [])
  · exact d.trans (by change _ ≤ 7 * ε; linarith only [])
  · exact e.trans (by change _ ≤ 9 * ε; linarith only [])
  · exact f.trans (by change _ ≤ 8 * ε; linarith only [])
  · exact (minus (h 0) u).trans (by change _ ≤ 7 * ε; linarith only [])
  · exact (minus (h 1) v).trans (by change _ ≤ 9 * ε; linarith only [])
  · exact (minus (h 2) w).trans (by change _ ≤ 8 * ε; linarith only [])
  · exact (minus (h 3) d).trans (by change _ ≤ 8 * ε; linarith only [])
  · exact (minus (h 4) e).trans (by change _ ≤ 10 * ε; linarith only [])
  · exact (minus (h 5) f).trans (by change _ ≤ 9 * ε; linarith only [])

theorem stable (a y : Block) {ε : ℝ} (h : ∀ i, ‖a i - measure y i‖ ≤ ε)
    (i : Fin 12) : ‖decode a i - y i‖ ≤ 10 * ε := by
  have b := coordinate_bound (a - measure y) h i
  rw [decode_sub, inverse, Pi.sub_apply] at b
  exact b.trans (mul_le_mul_of_nonneg_right (by fin_cases i <;> norm_num [cost])
    ((norm_nonneg _).trans (h 0)))

/-- Sharp for independent errors in the twelve supplied fold coordinates. -/
def witness : Block := ![0,0,-1,0,1,0,-1,-1,0,1,1,1]

theorem attained : (∀ i, ‖witness i‖ ≤ 1) ∧ decode witness 10 = 10 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [witness]
  · norm_num [decode, witness]

theorem integer_recovery (a y : Block) {ε : ℝ} (h : ∀ i, ‖a i - measure y i‖ ≤ ε)
    (small : ε < 1/20) (i : Fin 12) (z : ℤ) (hz : y i = z) :
    round (decode a i).re = z := by
  have b := (Complex.abs_re_le_norm _).trans (stable a y h i)
  rw [hz, Complex.sub_re, Complex.intCast_re] at b
  have t := abs_lt.mp (show |(decode a i).re - (z : ℝ)| < 1/2 by linarith)
  exact round_eq_iff.mpr ⟨by linarith [t.1], by linarith [t.2]⟩

open FVLT.Mask

def block (h j : ℕ) (x : ℕ → ℂ) : Block := fun i => x (j + i.val*h)

def pair (h : ℕ) (x : ℕ → ℂ) (n : ℕ) := x n + x (n+6*h)

def readFolds (h j : ℕ) (x : ℕ → ℂ) : Block :=
  let p := pair h x
  ![p j,p (j+h),p (j+2*h),p (j+3*h),p (j+4*h),p (j+5*h),
    -p (2*j),-p (2*(j+h)),-p (2*(j+2*h)),
    -p (3*j),-p (3*(j+h)),x j + x (j+4*h) + x (j+8*h)]

variable {x : ℕ → ℂ} {h j : ℕ}

theorem folds_eq (hh : h % 6 = 0) (r : Rules h x) (hj : Core j) (b : j ≤ h) :
    readFolds h j x = measure (block h j x) := by
  have d (n : ℕ) (c : Core n) (l : n ≤ 3*h) :
      -pair h x (2*n) = x n + x (n+3*h) := by
    unfold pair
    rw [show 2*n+6*h = 2*(n+3*h) by omega, r.twice n c (by omega),
      r.twice _ (shift hh c 3) (by omega)]
    ring
  have t (n : ℕ) (c : Core n) (l : n ≤ 2*h) :
      -pair h x (3*n) = x n + x (n+2*h) := by
    unfold pair
    rw [show 3*n+6*h = 3*(n+2*h) by omega, r.thrice n c (by omega),
      r.thrice _ (shift hh c 2) (by omega)]
    ring
  have c1 : Core (j+h) := by simpa using shift hh hj 1
  unfold readFolds
  dsimp only
  rw [d j hj (by omega), d _ c1 (by omega), d _ (shift hh hj 2) (by omega),
      t j hj (by omega), t _ c1 (by omega)]
  funext i
  fin_cases i <;> norm_num [measure, block, pair, Fin.val_ofNat] <;>
    (apply congrArg x; omega)

theorem signal_bound (hh : h % 6 = 0) (r : Rules h x) (hj : Core j) (b : j ≤ h)
    (a : Block) {ε : ℝ} (err : ∀ i, ‖a i - readFolds h j x i‖ ≤ ε) (i : Fin 12) :
    ‖decode a i - x (j + i.val*h)‖ ≤ 10 * ε := by
  rw [folds_eq hh r hj b] at err
  exact stable a (block h j x) err i

/-- Extending reconstructed cores by the same arithmetic rules preserves the bound. -/
theorem expansion {z : ℕ → ℂ} (r : Rules h x) (s : Rules h z) {ε : ℝ} (e : 0 ≤ ε)
    (bound : ∀ k, Core k → k ≤ 12*h → ‖z k - x k‖ ≤ 10 * ε)
    (n : ℕ) (p : 0 < n) (b : n ≤ 12*h) : ‖z n - x n‖ ≤ 10 * ε := by
  by_cases hs : Supported n
  · obtain ⟨k,c,hk⟩ := hs
    have g := bound k c (by omega)
    rcases hk with rfl|rfl|rfl|rfl
    · exact g
    · rw [s.twice k c b, r.twice k c b, show -z k - -x k = -(z k - x k) by ring, norm_neg]
      exact g
    · rw [s.thrice k c b, r.thrice k c b, show -z k - -x k = -(z k - x k) by ring, norm_neg]
      exact g
    · rw [s.six k c b, r.six k c b]
      exact g
  · rw [s.off n p b hs, r.off n p b hs, sub_self, norm_zero]
    positivity

#print axioms folds_eq
#print axioms coordinate_bound
#print axioms signal_bound
#print axioms expansion

#print axioms inverse
#print axioms stable
#print axioms attained
#print axioms integer_recovery
end
end FVLT.Stability
