import SectorLimit
namespace FVLT.GridFourier
open FVLT.Mask Finset
noncomputable section

/-- Physical bin 2k has order 360360 / gcd(k,360360). -/
def sector (k : ℕ) := 360360 / Nat.gcd k 360360

lemma gcd_short (k : ℕ) (v : Visible k) : Nat.gcd k 360360 = Nat.gcd k 60060 := by
  apply Nat.dvd_antisymm
  · let d := Nat.gcd k 360360
    have dk : d ∣ k := Nat.gcd_dvd_left _ _
    obtain ⟨m,hm⟩ := (show d ∣ 360360 from Nat.gcd_dvd_right _ _)
    have two : 2 ∣ m := by
      by_contra h
      have co : Nat.Coprime 8 m := by
        change Nat.gcd 8 m = 1
        rw [Nat.gcd_rec]
        have cases : m%8=1 ∨ m%8=3 ∨ m%8=5 ∨ m%8=7 := by omega
        rcases cases with a|a|a|a <;> rw [a] <;> decide
      exact v.1 (dvd_trans (co.dvd_of_dvd_mul_left (show 8 ∣ m*d by rw [mul_comm,← hm]; decide)) dk)
    have three : 3 ∣ m := by
      by_contra h
      have co : Nat.Coprime 9 m := by
        change Nat.gcd 9 m = 1
        rw [Nat.gcd_rec]
        have cases : m%9=1 ∨ m%9=2 ∨ m%9=4 ∨ m%9=5 ∨ m%9=7 ∨ m%9=8 := by omega
        rcases cases with a|a|a|a|a|a <;> rw [a] <;> decide
      exact v.2 (dvd_trans (co.dvd_of_dvd_mul_left (show 9 ∣ m*d by rw [mul_comm,← hm]; decide)) dk)
    obtain ⟨t,ht⟩ := (show 6 ∣ m by omega)
    rw [ht,← mul_assoc,mul_comm d 6,mul_assoc] at hm
    exact Nat.dvd_gcd dk ⟨t, by change 60060 = d*t; omega⟩
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (by decide : 60060 ∣ 360360))

lemma same_sector {k l : ℕ} (vk : Visible k) (vl : Visible l)
    (e : k%60060 = l%60060) : sector k = sector l := by
  unfold sector
  rw [gcd_short k vk,gcd_short l vl,Nat.gcd_comm k,Nat.gcd_comm l,
    Nat.gcd_rec 60060 k,Nat.gcd_rec 60060 l,e]

def comb (z : ℂ) (n : ℕ) : ℂ :=
  if 360360 < n ∧ n%6 = 1 then z^(n-360361) else 0

theorem comb_rules (z : ℂ) : Rules 60060 (comb z) where
  twice j _ b := by simp [comb, show ¬(360360 < j ∧ j%6=1) by omega,
    show ¬(360360 < 2*j ∧ 2*j%6=1) by omega]
  thrice j _ b := by simp [comb, show ¬(360360 < j ∧ j%6=1) by omega,
    show ¬(360360 < 3*j ∧ 3*j%6=1) by omega]
  six j _ b := by simp [comb, show ¬(360360 < j ∧ j%6=1) by omega]
  off n _ _ u := by
    unfold comb
    split
    next h => exact False.elim (u ⟨n,Or.inl h.2,Or.inl rfl⟩)
    next => rfl

lemma group_six (f : ℕ → ℂ) (m : ℕ) :
    ∑ n ∈ range (6*m), f n = ∑ i ∈ range m, ∑ j ∈ range 6, f (6*i+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ _ m]

theorem comb_coeff {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360) (k l : ℕ) :
    coeff 360360 ζ (fold (comb (ζ^k))) l =
      if l%60060 = k%60060 then (60060 : ℂ) else 0 := by
  have h6 : IsPrimitiveRoot (ζ^6) 60060 := by
    refine ⟨by rw [← pow_mul]; exact hz.pow_eq_one, ?_⟩
    intro a ha
    rw [← pow_mul] at ha
    have h := hz.dvd_of_pow_eq_one _ ha
    omega
  have step (i : ℕ) (hi : i < 60060) (j : ℕ) (hj : j < 6) :
      fold (comb (ζ^k)) (6*i+j) = if j=0 then (ζ^k)^(6*i) else 0 := by
    unfold fold comb
    rw [ite_eq_right (by omega)]
    by_cases e : j = 0
    · rw [ite_eq_left (by omega),ite_eq_left e,show 6*i+j+1+360360-360361 = 6*i by omega,zero_add]
    · rw [ite_eq_right (by omega),ite_eq_right e,zero_add]
  unfold coeff
  rw [show 360360 = 6*60060 by decide,group_six]
  refine Eq.trans ?_ (ortho h6 (Nat.mod_lt k (by decide)) (Nat.mod_lt l (by decide)))
  apply sum_congr rfl
  intro i hi
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by decide : 0 < 6))]
  · rw [step i (mem_range.mp hi) 0 (by decide),ite_eq_left rfl,add_zero,div_pow,
      congr_power h6.pow_eq_one (show k%60060%60060=k%60060 by omega),
      congr_power h6.pow_eq_one (show l%60060%60060=l%60060 by omega)]
    simp only [← pow_mul]
    congr 2 <;> ring
  · intro j hj ne
    rw [step i (mem_range.mp hi) j (mem_range.mp hj),ite_eq_right ne,zero_div]

theorem lose_any_one {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360) (k : ℕ) (vk : Visible k) :
    ∃ x y : ℕ → ℂ, Rules 60060 x ∧ Rules 60060 y ∧ x 360361 ≠ y 360361 ∧
      (∀ l < 360360, Visible l → sector l ≠ sector k →
         coeff 360360 ζ (fold x) l = coeff 360360 ζ (fold y) l) := by
  refine ⟨comb (ζ^k),fun _ => 0,comb_rules _,?_,?_,?_⟩
  · constructor <;> intros <;> simp
  · norm_num [comb]
  · intro l hl vl ne
    rw [comb_coeff hz,ite_eq_right (fun e => ne (same_sector vl vk e))]
    simp [coeff,fold]

#print axioms lose_any_one
end
end FVLT.GridFourier
