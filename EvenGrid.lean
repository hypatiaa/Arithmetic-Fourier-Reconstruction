import Spectrum

namespace FVLT.EvenGrid
open FVLT.Mask
variable {h : ℕ} {f : ℕ → ℂ}

def HalfZero (h : ℕ) (f : ℕ → ℂ) :=
  ∀ n, 0 < n → n ≤ 6*h → f n + f (n+6*h) = 0

lemma half (hf : HalfZero h f) {j : ℕ} (p : 0 < j) (b : j ≤ 6*h) :
    f (j+6*h) = -f j := by linear_combination hf j p b

lemma quarter (hh : h % 6 = 0) (r : Rules h f) (hf : HalfZero h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ 3*h) :
    f (j+3*h) = -f j := by
  have e := hf (2*j) (by omega) (by omega)
  rw [show 2*j+6*h = 2*(j+3*h) by omega, r.twice j hj (by omega),
      r.twice _ (shift hh hj 3) (by omega)] at e
  linear_combination -e

lemma sixth (hh : h % 6 = 0) (r : Rules h f) (hf : HalfZero h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ 2*h) :
    f (j+2*h) = -f j := by
  have e := hf (3*j) (by omega) (by omega)
  rw [show 3*j+6*h = 3*(j+2*h) by omega, r.thrice j hj (by omega),
      r.thrice _ (shift hh hj 2) (by omega)] at e
  linear_combination -e



theorem first_block (hh : h % 6 = 0) (r : Rules h f) (hf : HalfZero h f)
    {j : ℕ} (hj : Core j) (p : 0 < j) (b : j ≤ h) : f j = 0 := by
  have hj1 : Core (j+h) := by simpa using shift hh hj 1
  have a := quarter hh r hf hj p (by omega)
  have c := sixth hh r hf hj1 (by omega) (by omega)
  rw [show j+h+2*h=j+3*h by omega] at c
  have e := hf (6*j) (by omega) (by omega)
  rw [show 6*j+6*h=6*(j+h) by omega,r.six _ hj (by omega),r.six _ hj1 (by omega)] at e
  linear_combination (1/2 : ℂ) * e + (1/2 : ℂ) * a - (1/2 : ℂ) * c

lemma core_zero (hh : h % 6 = 0) (r : Rules h f) (hf : HalfZero h f)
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

theorem unique_zero (hh : h % 6 = 0) (r : Rules h f) (hf : HalfZero h f)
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

#print axioms unique_zero
end FVLT.EvenGrid

namespace FVLT.GridFourier
open Finset
noncomputable section

def coeff (N : ℕ) (ζ : ℂ) (x : ℕ → ℂ) (k : ℕ) :=
  ∑ j ∈ range N, x j / (ζ^k)^j

lemma ortho {N : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ N) {i j : ℕ}
    (hi : i < N) (hj : j < N) :
    ∑ k ∈ range N, (ζ^i / ζ^j)^k = if j = i then (N : ℂ) else 0 := by
  have zn := hz.ne_zero (by omega)
  split
  next h => simp [h, div_self (pow_ne_zero i zn)]
  next h =>
    have ne : ζ^i / ζ^j ≠ 1 := fun e => h (hz.pow_inj hi hj
      ((div_eq_one_iff_eq (pow_ne_zero j zn)).mp e)).symm
    have u : (ζ^i / ζ^j)^N = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, Nat.mul_comm i N, Nat.mul_comm j N,
        pow_mul,pow_mul,hz.pow_eq_one,one_pow,one_pow,div_one]
    rw [geom_sum_eq ne,u,sub_self,zero_div]

theorem inversion {N : ℕ} {ζ : ℂ} (hz : IsPrimitiveRoot ζ N)
    (x : ℕ → ℂ) {i : ℕ} (hi : i < N) :
    ∑ k ∈ range N, coeff N ζ x k * (ζ^k)^i = x i * N := by
  unfold coeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have step (j k : ℕ) : x j / (ζ^k)^j * (ζ^k)^i = x j * (ζ^i / ζ^j)^k := by
      rw [div_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm k j,Nat.mul_comm k i]
      ring
    simp_rw [step]
    rw [← Finset.mul_sum,ortho hz hi hi,ite_eq_left rfl]
  · intro j hj ne
    have step (k : ℕ) : x j / (ζ^k)^j * (ζ^k)^i = x j * (ζ^i / ζ^j)^k := by
      rw [div_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm k j,Nat.mul_comm k i]
      ring
    simp_rw [step]
    rw [← Finset.mul_sum,ortho hz hi (mem_range.mp hj),ite_eq_right ne,mul_zero]
end
end FVLT.GridFourier
