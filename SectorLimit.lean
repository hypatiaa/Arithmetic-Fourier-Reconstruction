import EvenGrid
namespace FVLT.GridFourier
open Finset FVLT.Mask
noncomputable section

def Visible (k : ℕ) := ¬ 8 ∣ k ∧ ¬ 9 ∣ k
def fold (x : ℕ → ℂ) (n : ℕ) := x (n+1) + x (n+1+360360)

lemma forced_zero (x : ℕ → ℂ) (r : Rules 60060 x) (n : ℕ) (hn : n < 360360)
    (h : 4 ∣ n+1 ∨ 9 ∣ n+1) : fold x n = 0 := by
  have off (m : ℕ) (p : 0 < m) (b : m ≤ 720720) (e : 4 ∣ m ∨ 9 ∣ m) : x m = 0 := by
    apply r.off m p b
    rintro ⟨j,hj,hj'⟩
    unfold Core at hj
    omega
  unfold fold
  rw [off _ (by omega) (by omega) h,off _ (by omega) (by omega) (by omega),zero_add]

lemma congr_power {z : ℂ} {d i j : ℕ} (e : z^d = 1) (h : i % d = j % d) :
    z^i = z^j := by
  have aux (k : ℕ) : z^k = z^(k%d) := by
    calc
      _ = z^(k%d+d*(k/d)) := congrArg (z^·) (Nat.mod_add_div k d).symm
      _ = _ := by rw [pow_add,pow_mul,e,one_pow,mul_one]
  rw [aux i,aux j,h]

theorem rectangle {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360) (x : ℕ → ℂ)
    (r : Rules 60060 x)
    (zero : ∀ k < 360360, Visible k → coeff 360360 ζ (fold x) k = 0)
    (i : ℕ) (hi : i < 360360) : fold x i = 0 := by
  let a := i % 45045 + 45045 * (3 - (i % 45045) % 4)
  let b := i % 40040 + 40040 * ((i % 40040 + 1) % 9)
  let c := (a+b+360360-i)%360360
  have ha : a < 360360 := by unfold a; omega
  have hb : b < 360360 := by unfold b; omega
  have hc : c < 360360 := Nat.mod_lt _ (by decide)
  have ai : a % 45045 = i % 45045 := by unfold a; simp [Nat.add_mod]
  have bi : b % 40040 = i % 40040 := by unfold b; simp [Nat.add_mod]
  have ac : (a+1)%4 = 0 := by unfold a; omega
  have bc : (b+1)%9 = 0 := by unfold b; omega
  have ca : c % 40040 = a % 40040 := by unfold c; omega
  have cb : c % 45045 = b % 45045 := by unfold c; omega
  have za := forced_zero x r a ha (Or.inl (by omega))
  have zb := forced_zero x r b hb (Or.inr (by omega))
  have zc := forced_zero x r c hc (Or.inl (by omega))
  let F := coeff 360360 ζ (fold x)
  have E : (∑ k ∈ range 360360, F k * (ζ^k)^i) + (∑ k ∈ range 360360, F k * (ζ^k)^c) =
      (∑ k ∈ range 360360, F k * (ζ^k)^a) + (∑ k ∈ range 360360, F k * (ζ^k)^b) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    by_cases h8 : 8 ∣ k
    · have e : (ζ^k)^45045 = 1 := by
        obtain ⟨l,rfl⟩ := h8
        rw [← pow_mul,show 8*l*45045=360360*l by omega,pow_mul,hz.pow_eq_one,one_pow]
      rw [congr_power e ai,congr_power e cb]
    by_cases h9 : 9 ∣ k
    · have e : (ζ^k)^40040 = 1 := by
        obtain ⟨l,rfl⟩ := h9
        rw [← pow_mul,show 9*l*40040=360360*l by omega,pow_mul,hz.pow_eq_one,one_pow]
      rw [congr_power e bi,congr_power e ca,add_comm]
    have z : F k = 0 := zero k (mem_range.mp hk) ⟨h8,h9⟩
    simp only [z,zero_mul]
  unfold F at E
  rw [inversion hz _ hi,inversion hz _ hc,inversion hz _ ha,inversion hz _ hb,za,zb,zc] at E
  simpa using E

theorem recover144 {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360)
    {x y : ℕ → ℂ} (rx : Rules 60060 x) (ry : Rules 60060 y)
    (agree : ∀ k < 360360, Visible k → coeff 360360 ζ (fold x) k = coeff 360360 ζ (fold y) k)
    (n : ℕ) (p : 0 < n) (b : n ≤ 720720) : x n = y n := by
  have r := diff_rules rx ry
  have z : ∀ k < 360360, Visible k → coeff 360360 ζ (fold (fun j => x j - y j)) k = 0 := by
    intro k hk v
    have q := sub_eq_zero.mpr (agree k hk v)
    unfold coeff at *
    rw [← sum_sub_distrib] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro j _
    unfold fold
    dsimp only
    ring
  apply sub_eq_zero.mp
  apply FVLT.EvenGrid.unique_zero (by decide : 60060%6=0) r _ n p b
  intro j hj bj
  have e := rectangle hz _ r z (j-1) (by omega)
  unfold fold at e
  rw [Nat.sub_add_cancel hj] at e
  exact e
#print axioms recover144
end
end FVLT.GridFourier
