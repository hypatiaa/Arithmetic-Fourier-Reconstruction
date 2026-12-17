import Mathlib
namespace FVLT.Mask
-- Samples numbered 1..12h, with the final sample stored at index 0 in the FFT.
def Core (j : ℕ) := j % 6 = 1 ∨ j % 6 = 5
def Supported (n : ℕ) := ∃ j, Core j ∧ (n = j ∨ n = 2*j ∨ n = 3*j ∨ n = 6*j)
structure Rules (h : ℕ) (f : ℕ → ℂ) : Prop where
  twice : ∀ j, Core j → 2*j ≤ 12*h → f (2*j) = -f j
  thrice : ∀ j, Core j → 3*j ≤ 12*h → f (3*j) = -f j
  six : ∀ j, Core j → 6*j ≤ 12*h → f (6*j) = f j
  off : ∀ n, 0 < n → n ≤ 12*h → ¬ Supported n → f n = 0

def Folds (h : ℕ) (f : ℕ → ℂ) :=
  (∀ n, 0 < n → n ≤ 6*h → f n + f (n+6*h) = 0) ∧
  (∀ n, 0 < n → n ≤ 4*h → f n + f (n+4*h) + f (n+8*h) = 0)

variable {h : ℕ} {f : ℕ → ℂ}

lemma shift (hh : h % 6 = 0) {j : ℕ} (hj : Core j) (m : ℕ) : Core (j+m*h) := by
  unfold Core at *
  simpa [Nat.add_mod, Nat.mul_mod,hh] using hj

lemma half (hf : Folds h f) {j : ℕ} (p : 0 < j) (b : j ≤ 6*h) :
    f (j+6*h) = -f j := by linear_combination hf.1 j p b

lemma quarter (hh : h % 6 = 0) (r : Rules h f) (hf : Folds h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ 3*h) :
    f (j+3*h) = -f j := by
  have e := hf.1 (2*j) (by omega) (by omega)
  rw [show 2*j+6*h = 2*(j+3*h) by omega, r.twice j hj (by omega),
      r.twice _ (shift hh hj 3) (by omega)] at e
  linear_combination -e

lemma sixth (hh : h % 6 = 0) (r : Rules h f) (hf : Folds h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ 2*h) :
    f (j+2*h) = -f j := by
  have e := hf.1 (3*j) (by omega) (by omega)
  rw [show 3*j+6*h = 3*(j+2*h) by omega, r.thrice j hj (by omega),
      r.thrice _ (shift hh hj 2) (by omega)] at e
  linear_combination -e

theorem first_block (hh : h % 6 = 0) (r : Rules h f) (hf : Folds h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ h) : f j = 0 := by
  have hj1 : Core (j+h) := by simpa using shift hh hj 1
  have e := hf.2 j p (by omega)
  have a := quarter hh r hf hj p (by omega)
  have c := sixth hh r hf hj1 (by omega) (by omega)
  rw [show j+h+2*h=j+3*h by omega] at c
  rw [show j+4*h=j+h+3*h by omega, quarter hh r hf hj1 (by omega) (by omega),
      show j+8*h=j+2*h+6*h by omega, half hf (by omega) (by omega),
      sixth hh r hf hj p (by omega)] at e
  linear_combination e + c - a

lemma core_zero (hh : h % 6 = 0) (r : Rules h f) (hf : Folds h f)
    (j : ℕ) (hj : Core j) (p : 0 < j) (b : j ≤ 12*h) : f j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have down (m : ℕ) (hm : m*h < j) : Core (j-m*h) := by
      have e : j = (j-m*h)+m*h := by omega
      have z : j%6=(j-m*h)%6 := by
        calc
          _ = ((j-m*h)+m*h)%6 := congrArg (· % 6) e
          _ = _ := by simp [Nat.add_mod,Nat.mul_mod,hh]
      unfold Core at *
      omega
    by_cases a : j ≤ h
    · exact first_block hh r hf hj p a
    by_cases u : j ≤ 2*h
    · have hc := down 1 (by omega)
      have h2 := quarter hh r hf hc (by omega) (by omega)
      have h3 := sixth hh r hf hj p (by omega)
      rw [show j-1*h+3*h = j+2*h by omega, ih _ (by omega) hc (by omega) (by omega)] at h2
      linear_combination h3 - h2
    by_cases v : j ≤ 3*h
    · have hc := down 2 (by omega)
      have e := sixth hh r hf hc (by omega) (by omega)
      rw [show j-2*h+2*h=j by omega, ih _ (by omega) hc (by omega) (by omega)] at e
      simpa using e
    by_cases z : j ≤ 6*h
    · have hc := down 3 (by omega)
      have e := quarter hh r hf hc (by omega) (by omega)
      rw [show j-3*h+3*h=j by omega, ih _ (by omega) hc (by omega) (by omega)] at e
      simpa using e
    have hc := down 6 (by omega)
    have e := half hf (j:=j-6*h) (by omega) (by omega)
    rw [show j-6*h+6*h=j by omega, ih _ (by omega) hc (by omega) (by omega)] at e
    simpa using e

theorem unique_zero (hh : h % 6 = 0) (r : Rules h f) (hf : Folds h f)
    (n : ℕ) (p : 0 < n) (b : n ≤ 12*h) : f n = 0 := by
  by_cases hs : Supported n
  · obtain ⟨j,hj,e⟩ := hs
    have z := core_zero hh r hf j hj (by omega) (by omega)
    rcases e with rfl|rfl|rfl|rfl
    · exact z
    · rw [r.twice _ hj b,z,neg_zero]
    · rw [r.thrice _ hj b,z,neg_zero]
    · rw [r.six _ hj b,z]
  · exact r.off _ p b hs
end FVLT.Mask
