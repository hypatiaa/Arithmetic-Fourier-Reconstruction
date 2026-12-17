import SixthFourier

open Sixth ZMod
namespace FoldReview

def orbit (f : G → ℂ) (a : G) (n : ℕ) : G → ℂ :=
  ∑ j ∈ Finset.range n, shiftF (↑j*a) f

lemma orbit_fixed (f : G → ℂ) (a : G) (d : ℕ) (cycle : (d : G)*a = 0) :
    shiftF a (orbit f a d) = orbit f a d := by
  funext i
  unfold shiftF orbit
  simp only [Finset.sum_apply,shiftF]
  let h : ℕ → ℂ := fun j => f (i + (j : G)*a)
  have shift (j : ℕ) : f (i+a+(j : G)*a) = h (j+1) := by
    unfold h
    push_cast
    ring_nf
  have e : h d = h 0 := by simp [h,cycle]
  simp only [shift]
  change (∑ j ∈ Finset.range d, h (j+1)) = ∑ j ∈ Finset.range d, h j
  have eq := (Finset.sum_range_succ' h d).symm.trans (Finset.sum_range_succ h d)
  rw [e] at eq
  exact add_right_cancel eq

theorem fold_agreement (x y : G → ℂ) (d : ℕ) (dv : d ∣ 720720) (big : 6 < d)
    (visible : ∀ k : G, 6 < Nat.gcd k.val 720720 → dft x k = dft y k) :
    orbit x (↑(720720/d)) d = orbit y (↑(720720/d)) d := by
  let a : G := ↑(720720/d)
  have cyc : (d : G)*a = 0 := by
    unfold a
    rw [← Nat.cast_mul,Nat.mul_div_cancel' dv]
    decide
  apply dft.injective
  funext k
  by_cases e : stdAddChar (a*k) = 1
  · have ak : a*k = 0 := injective_stdAddChar (e.trans (AddChar.map_zero_eq_one _).symm)
    have h : 720720 ∣ (720720/d)*k.val := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
      exact ak
    have pos : 0 < 720720/d := Nat.div_pos (Nat.le_of_dvd (by decide) dv) (by omega)
    have dk : d ∣ k.val := by
      obtain ⟨l,hl⟩ := h
      refine ⟨l,mul_left_cancel₀ pos.ne' ?_⟩
      rw [hl,← mul_assoc,Nat.div_mul_cancel dv]
    have eq := visible k (lt_of_lt_of_le big (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_right _ (by decide)) (Nat.dvd_gcd dk dv)))
    simp only [orbit,map_sum,Finset.sum_apply,shifted,eq]
  · have zero (f : G → ℂ) : dft (orbit f a d) k = 0 := by
      have eq := shifted a k (orbit f a d)
      rw [orbit_fixed f a d cyc] at eq
      by_contra hn
      exact e (mul_right_cancel₀ hn (eq.symm.trans (one_mul _).symm))
    exact (zero x).trans (zero y).symm

-- One occurrence is isolated. All other contributions are bounded together.
theorem interval_step (y x m M l u : ℝ)
    (bounds : m - l ≤ y - x ∧ y - x ≤ M - u) :
    y - M + u ≤ x ∧ x ≤ y - m + l := by
  constructor <;> linarith

theorem signed_step (y x m M l u : ℝ)
    (bounds : m + u ≤ y + x ∧ y + x ≤ M + l) :
    m - y + u ≤ x ∧ x ≤ M - y + l := by
  constructor <;> linarith

theorem collapse {ι : Type} (P : (ι → ℝ) → Prop) (L U : ℕ → ι → ℝ)
    (init : ∀ x, P x → ∀ i, L 0 i ≤ x i ∧ x i ≤ U 0 i)
    (step : ∀ n x, P x → (∀ i, L n i ≤ x i ∧ x i ≤ U n i) →
      ∀ i, L (n+1) i ≤ x i ∧ x i ≤ U (n+1) i)
    (n : ℕ) (done : L n = U n) (x y : ι → ℝ) (hx : P x) (hy : P y) : x = y := by
  have bound (v : ι → ℝ) (hv : P v) (k : ℕ) : ∀ i, L k i ≤ v i ∧ v i ≤ U k i := by
    induction k with
    | zero => exact init _ hv
    | succ k ih => exact step k v hv ih
  funext i
  have a := bound x hx n i
  have b := bound y hy n i
  rw [done] at a b
  exact (le_antisymm a.2 a.1).trans (le_antisymm b.1 b.2)
#print axioms fold_agreement
#print axioms interval_step
#print axioms signed_step
#print axioms collapse
end FoldReview
