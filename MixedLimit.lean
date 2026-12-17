import Capacity

/-! Two disjoint spectral witnesses per odd part. No rank table is assumed. -/
namespace FVLT.GridFourier.Mixed
open FVLT.Mask Finset
noncomputable section
set_option maxHeartbeats 2000000

def tags : Finset ℕ :=
  {1,5,7,11,13,35,55,65,77,91,143,385,455,715,1001,5005,
   8,40,56,88,104,280,440,520,616,728,1144,3080,3640,5720,8008,40040}

def tag (q : ℕ) : ℕ :=
  let m := q / Nat.gcd q 36
  if 4 ∣ m then 2*m else if 2 ∣ m then 4*m else m

open scoped Classical
def piece (t : ℕ) (z : ℕ → ℂ) (n : ℕ) :=
  if t ∣ n ∧ Core (n/t) then z (n/t) else 0

def probe (z : ℕ → ℂ) (n : ℕ) :=
  piece 1 z n - piece 2 z n - piece 3 z n + piece 6 z n

lemma values (z : ℕ → ℂ) (j : ℕ) (hj : Core j) :
    probe z j = z j ∧ probe z (2*j) = -z j ∧
    probe z (3*j) = -z j ∧ probe z (6*j) = z j := by
  unfold Core at hj
  have e11 : piece 1 z j = z j := by
    unfold piece Core
    rw [ite_eq_left (by omega)]
    simp
  have e12 : piece 2 z j = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e13 : piece 3 z j = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e16 : piece 6 z j = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e21 : piece 1 z (2*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e22 : piece 2 z (2*j) = z j := by
    unfold piece Core
    rw [ite_eq_left (by omega)]
    simp
  have e23 : piece 3 z (2*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e26 : piece 6 z (2*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e31 : piece 1 z (3*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e32 : piece 2 z (3*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e33 : piece 3 z (3*j) = z j := by
    unfold piece Core
    rw [ite_eq_left (by omega)]
    simp
  have e36 : piece 6 z (3*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e61 : piece 1 z (6*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e62 : piece 2 z (6*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e63 : piece 3 z (6*j) = 0 := by
    unfold piece Core
    rw [ite_eq_right (by omega)]
  have e66 : piece 6 z (6*j) = z j := by
    unfold piece Core
    rw [ite_eq_left (by omega)]
    simp
  simp only [probe,e11,e12,e13,e16,e21,e22,e23,e26,e31,e32,e33,e36,e61,e62,e63,e66,sub_zero,zero_sub,add_zero,zero_add,and_self]
lemma laws (z : ℕ → ℂ) : Rules 60060 (probe z) where
  twice j h _ := by rw [(values z j h).2.1,(values z j h).1]
  thrice j h _ := by rw [(values z j h).2.2.1,(values z j h).1]
  six j h _ := by rw [(values z j h).2.2.2,(values z j h).1]
  off n _ _ h := by
    have u : ∀ t, t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6 → piece t z n = 0 := by
      intro t ht
      refine ite_eq_right ?_
      intro a
      apply h
      refine ⟨n/t,a.2,?_⟩
      have e := Nat.mul_div_cancel' a.1
      rcases ht with rfl|rfl|rfl|rfl <;> omega
    unfold probe
    rw [u 1 (by decide),u 2 (by decide),u 3 (by decide),u 6 (by decide)]
    ring

lemma shift_piece (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6)
    (z : ℂ) (n : ℕ) : piece t (fun j => z^j) (36+n) = z^(36/t) * piece t (fun j => z^j) n := by
  unfold piece Core
  rcases ht with rfl|rfl|rfl|rfl <;>
    split_ifs <;> first | omega | (solve | simp) | (rw [← pow_add]; congr 1; omega)

lemma shifted_sum (f : ℕ → ℂ) (c : ℂ) (step : ∀ n, f (36+n) = c*f n)
    (period : c^20020 = 1) (nz : (∑ n ∈ range 720720, f n) ≠ 0) : c = 1 := by
  have it (i n : ℕ) : f (36*i+n) = c^i*f n := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 36*(i+1)+n=36+(36*i+n) by omega,step,ih,pow_succ]
      ring
  have endp (i : ℕ) : f (720720+i) = f i := by
    rw [show 720720=36*20020 by decide,it,period,one_mul]
  have e := sum_range_add f 720720 36
  rw [show 720720+36=36+720720 by decide,sum_range_add f 36 720720] at e
  simp only [endp, step, ← mul_sum] at e
  apply mul_right_cancel₀ nz
  rw [one_mul]
  exact add_left_cancel (e.trans (add_comm _ _))

lemma detect {ζ z : ℂ} (hz : IsPrimitiveRoot ζ 720720) {d : ℕ}
    (hd : d ∈ tags) (root : IsPrimitiveRoot z d) (t : ℕ)
    (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6) (k : ℕ)
    (nz : coeff 720720 ζ (fun i => piece t (fun j => z^j) (i+1)) k ≠ 0) :
    tag (720720 / Nat.gcd k 720720) = d := by
  have facts : ∀ u ∈ tags, ∀ s ∈ ({1,2,3,6} : Finset ℕ),
      u ∣ 36/s*20020 ∧
      (let m := u / Nat.gcd u (36/s)
       if 4 ∣ m then 2*m else if 2 ∣ m then 4*m else m) = u := by decide
  have H := facts d hd t (by simp only [mem_insert,mem_singleton]; exact ht)
  have Z := hz.ne_zero (by decide)
  have E : z^(36/t) / (ζ^k)^36 = 1 := by
    refine shifted_sum (fun i => piece t (fun j => z^j) (i+1) / (ζ^k)^i) _ ?_ ?_ nz
    · intro n

      rw [add_assoc,shift_piece t ht,pow_add (ζ^k),div_mul_div_comm]
    · rw [div_pow,← pow_mul,show z^(36/t*20020) = 1 from orderOf_dvd_iff_pow_eq_one.mp (root.eq_orderOf ▸ H.1),← pow_mul,
        show 36*20020=720720 by decide,pow_right_comm,hz.pow_eq_one,one_pow,div_one]
  have eq := congrArg orderOf ((div_eq_one_iff_eq (by exact pow_ne_zero _ (pow_ne_zero _ Z))).mp E)
  by_cases hk : k = 0
  · subst k
    simp only [pow_zero,one_pow,orderOf_one,orderOf_pow' z (show 36/t ≠ 0 by rcases ht with rfl|rfl|rfl|rfl <;> decide),root.eq_orderOf.symm] at eq
    have := H.2
    rw [eq] at this
    exact this
  rw [orderOf_pow' z (show 36/t ≠ 0 by rcases ht with rfl|rfl|rfl|rfl <;> decide),
    orderOf_pow' (ζ^k) (by decide : 36 ≠ 0),orderOf_pow' ζ hk,
    ← root.eq_orderOf,← hz.eq_orderOf,Nat.gcd_comm 720720 k] at eq
  unfold tag
  rw [← eq]
  exact H.2

theorem required {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720)
    {Q : Finset ℕ} (ok : FullSufficient ζ Q) :
    tags ⊆ ((720720 : ℕ).divisors ∩ Q).image tag := by
  intro d hd
  have dv : ∀ u ∈ tags, u ∣ 720720 := by decide
  have pos := Nat.pos_of_dvd_of_pos (dv d hd) (by decide : 0 < 720720)
  let z := ζ^(720720/d)
  have root : IsPrimitiveRoot z d := by
    have v := Nat.div_dvd_of_dvd (dv d hd)
    have h := hz.pow_of_dvd (Nat.div_pos (Nat.le_of_dvd (by decide) (dv d hd)) pos).ne' v
    rwa [Nat.div_div_self (dv d hd) (by decide)] at h
  by_contra miss
  have eq := ok (probe (fun j => z^j)) (fun _ => 0) (laws (fun j => z^j)) (by constructor <;> intros <;> simp)
  have bad : probe (fun j => z^j) 1 = 0 := by
    apply eq _ 1 (by decide) (by decide)
    intro k _ hk
    have vanish (t : ℕ) (ht : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 6) :
        coeff 720720 ζ (fun i => piece t (fun j => z^j) (i+1)) k = 0 := by
      by_contra nz
      apply miss
      exact mem_image.mpr ⟨_,mem_inter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k 720720),by decide⟩,hk⟩,detect hz hd root t ht k nz⟩
    have H := congrArg₂ (· + ·) (congrArg₂ (· - ·)
      (congrArg₂ (· - ·) (vanish 1 (by decide)) (vanish 2 (by decide)))
      (vanish 3 (by decide))) (vanish 6 (by decide))
    simpa only [coeff,probe,add_div,sub_div,sum_add_distrib,sum_sub_distrib,
      zero_div,sum_const_zero,sub_zero,add_zero] using H
  rw [(values (fun j => z^j) 1 (by unfold Core; decide)).1,pow_one] at bad
  exact (root.ne_zero pos.ne') bad

theorem at_most_208 {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720)
    {Q : Finset ℕ} (ok : FullSufficient ζ Q) :
    ((720720 : ℕ).divisors \ Q).card ≤ 208 := by
  have a := (card_le_card (required hz ok)).trans card_image_le
  rw [show tags.card = 32 by decide] at a
  have e := card_sdiff_add_card_inter (720720 : ℕ).divisors Q
  rw [all_count] at e
  omega

#print axioms required
#print axioms at_most_208
end
end FVLT.GridFourier.Mixed
