import MixedCapacity
namespace FVLT.GridFourier.Mixed
open Finset FVLT.Mask Module
noncomputable section
set_option maxHeartbeats 2000000
def ord (k : ℕ) := 720720 / Nat.gcd k 720720

lemma gcd_small (k : ℕ) (nk : ¬4 ∣ k) : Nat.gcd k 720720 ∣ 180180 := by
  let d := Nat.gcd k 720720
  have h : ¬4 ∣ d := fun e => nk (dvd_trans e (Nat.gcd_dvd_left _ _))
  obtain ⟨t,e⟩ := (show d ∣ 720720 from Nat.gcd_dvd_right _ _)
  have m : 4 ∣ t := by
    have q : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
    have r : d % 8 * (t%8) % 8 = 0 := by rw [← Nat.mul_mod,← e]
    have bd : d%8 < 8 := by omega
    interval_cases a : d%8 <;> omega
  obtain ⟨u,rfl⟩ := m
  exact ⟨u,by change 180180 = d*u; rw [mul_left_comm] at e; omega⟩

lemma same (k : ℕ) (h : ¬4 ∣ k) : ord (k+180180) = ord k := by
  unfold ord
  congr 1
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd ((Nat.dvd_add_iff_left (gcd_small (k+180180) (by omega))).mpr
      (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _)
  · exact Nat.dvd_gcd (dvd_add (Nat.gcd_dvd_left k 720720) (gcd_small k h)) (Nat.gcd_dvd_right _ _)

lemma high (k : ℕ) (h : 8 ∣ ord k) : ¬4 ∣ k := by
  intro a
  have b : 4 ∣ Nat.gcd k 720720 := Nat.dvd_gcd a (by decide)
  have z : 8*4 ∣ 720720 := by
    have u := Nat.mul_dvd_mul h b
    unfold ord at u
    rwa [Nat.div_mul_cancel (Nat.gcd_dvd_right k 720720)] at u
  omega

def short (Q : Finset ℕ) := (bins Q).filter fun k => 4 ∣ k ∨ k < 540540

lemma quarter_relation {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) (x : ℕ → ℂ)
    (r : Rules 60060 x) (k : ℕ) :
    let F := coeff 720720 ζ (fun i => x (i+1))
    F k + ζ^(720720-180180)*F (k+180180) +
      ζ^(720720-360360)*F (k+360360) + ζ^(720720-540540)*F (k+540540) = 0 := by
  dsimp only [coeff]
  simp only [mul_sum,← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have b := mem_range.mp hi
  by_cases h : 4 ∣ i+1
  · have z := r.off (i+1) (by omega) (by omega) (by
      rintro ⟨j,hj,hj'⟩; unfold Core at hj; omega)
    simp only [z,zero_div,mul_zero,add_zero]
  let u := ζ^180180
  have un : u ≠ 0 := pow_ne_zero _ (hz.ne_zero (by decide))
  have e : u^4 = 1 := by unfold u; rw [← pow_mul]; exact hz.pow_eq_one
  have ne : u^(i+1) ≠ 1 := by
    intro v
    unfold u at v
    rw [← pow_mul] at v
    have := hz.dvd_of_pow_eq_one _ v
    omega
  have vanish : 1 + (u^(i+1))⁻¹ + ((u^(i+1))⁻¹)^2 + ((u^(i+1))⁻¹)^3 = 0 := by
    have w : ((u^(i+1))⁻¹)^4 = 1 := by rw [inv_pow,pow_right_comm,e,one_pow,inv_one]
    apply (mul_eq_zero.mp (show ((u^(i+1))⁻¹-1)*(1 + (u^(i+1))⁻¹ +
       ((u^(i+1))⁻¹)^2 + ((u^(i+1))⁻¹)^3) = 0 by linear_combination w)).resolve_left
    exact sub_ne_zero.mpr (fun a => ne (inv_eq_one.mp a))
  have unit (j : ℕ) (hj : j ≤ 3) :
      ζ^(720720-180180*j) = (u^j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    unfold u
    rw [← pow_mul,← pow_add,Nat.sub_add_cancel (by omega),hz.pow_eq_one]
  have step (j : ℕ) (hj : j ≤ 3) :
      ζ^(720720-180180*j)*(x (i+1)/(ζ^(k+180180*j))^i) =
      x (i+1)/(ζ^k)^i * ((u^(i+1))⁻¹)^j := by
    rw [unit j hj,pow_add ζ k,pow_mul ζ 180180,mul_pow]
    change (u^j)⁻¹ * (x (i+1) / ((ζ^k)^i * (u^j)^i)) = _
    rw [inv_pow,pow_right_comm u (i+1),pow_succ]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  rw [step 1 (by decide),step 2 (by decide),step 3 (by decide)]
  linear_combination (x (i+1)/(ζ^k)^i)*vanish

lemma short_rank {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) {Q : Finset ℕ}
    (ok : FullSufficient ζ Q) : 240240 ≤ (short Q).card := by
  let T := sample 720720 ζ (fun k : ↥(short Q) => k.val)
  have inj : Function.Injective T := by
    intro v w h
    apply (recovery_iff ζ Q).mp ok
    funext k
    unfold measure
    rw [sample_eval,sample_eval]
    let F (v : DataVec) := coeff 720720 ζ (fun i => extend v (i+1))
    have get (l : ℕ) (hl : l ∈ short Q) : F v l = F w l := by
      have e := congrFun h (⟨l,hl⟩ : ↥(short Q))
      unfold T at e
      rw [sample_eval,sample_eval] at e
      exact e
    by_cases a : 4 ∣ k.val ∨ k.val < 540540
    · exact get _ (mem_filter.mpr ⟨k.property,a⟩)
    obtain ⟨b,c⟩ := mem_filter.mp k.property
    have d := mem_range.mp b
    let j := k.val-540540
    have hj : j < 180180 := by unfold j; omega
    have kj : k.val = j+540540 := by unfold j; omega
    change ord k.val ∈ Q at c
    rw [kj,show j+540540=j+360360+180180 by omega,same _ (by omega),
        show j+360360=j+180180+180180 by omega,same _ (by omega),same _ (by omega)] at c
    have E (l : ℕ) (hl : l < 540540) (u : ord l = ord j) : F v l = F w l := by
      apply get
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by change ord l ∈ Q; rw [u]; exact c⟩,Or.inr hl⟩
    have r (x : DataVec) : F x j + ζ^(720720-180180)*F x (j+180180) +
        ζ^(720720-360360)*F x (j+360360) + ζ^(720720-540540)*F x (j+540540) = 0 :=
      quarter_relation hz (extend x) (laws _) j
    have eq := (r v).trans (r w).symm
    rw [E j (by omega) rfl,E _ (by omega) (same j (by omega)),
      E (j+360360) (by omega) (by rw [show j+360360=j+180180+180180 by omega,
        same _ (by omega),same _ (by omega)])] at eq
    change F v k.val = F w k.val
    rw [kj]
    exact mul_left_cancel₀ (pow_ne_zero _ (hz.ne_zero (by decide))) (add_left_cancel eq)
  have h := LinearMap.finrank_le_finrank_of_injective inj
  simpa only [finrank_pi,Fintype.card_fin,Fintype.card_coe] using h


def fiber (q : ℕ) (m : ℕ) := (range m).filter fun k => ord k = q

lemma product_iff (q n m : ℕ) (x : ℕ × ℕ) :
    x ∈ fiber q n ×ˢ range m ↔ (x.1 < n ∧ ord x.1 = q) ∧ x.2 < m := by
  simp [fiber]

lemma blocks_aux (q : ℕ) (h : 8 ∣ q) (m L : ℕ) (pos : 0 < L)
    (move : ∀ k l, ¬4 ∣ k → ord (k+L*l) = ord k) (dv : 4 ∣ L) :
    (fiber q (L*m)).card = (fiber q L).card * m := by
  let f (x : ℕ × ℕ) := x.1+L*x.2
  conv => rhs; rw [← card_range m,← card_product]
  symm
  apply card_bij (fun x _ => f x)
  · intro x hx
    obtain ⟨⟨d,e⟩,z⟩ := (product_iff q L m x).mp hx
    apply mem_filter.mpr
    unfold f
    exact ⟨mem_range.mpr (by have := Nat.mul_le_mul_left L (show x.2+1 ≤ m by omega); rw [Nat.mul_succ] at this; omega),(move _ _ (high x.1 (by rw [e]; exact h))).trans e⟩
  · intro x hx y hy e
    have a := ((product_iff q L m x).mp hx).1.1
    have b := ((product_iff q L m y).mp hy).1.1
    unfold f at e
    have l : x.2 = y.2 := by
      rcases lt_trichotomy x.2 y.2 with i|i|i
      · have w := Nat.mul_le_mul_left L (show x.2+1 ≤ y.2 by omega)
        rw [Nat.mul_succ] at w
        omega
      · exact i
      · have w := Nat.mul_le_mul_left L (show y.2+1 ≤ x.2 by omega)
        rw [Nat.mul_succ] at w
        omega
    rw [l] at e
    exact Prod.ext (by omega) l
  · intro k hk
    obtain ⟨a,b⟩ := mem_filter.mp hk
    have d := mem_range.mp a
    have nk := high k (show 8 ∣ ord k by rw [b]; exact h)
    have bnd : k/L < m := (Nat.div_lt_iff_lt_mul pos).mpr (by rw [mul_comm]; exact d)
    refine ⟨(k%L,k/L),(product_iff q L m _).mpr ⟨⟨Nat.mod_lt k pos,?_⟩,bnd⟩,Nat.mod_add_div k L⟩
    have u := move (k%L) (k/L) (by
      intro w
      exact nk (Nat.mod_add_div k L ▸ dvd_add w (dvd_mul_of_dvd_left dv (k/L))))
    rw [Nat.mod_add_div] at u
    exact u.symm.trans b


lemma four_blocks (q : ℕ) (h : 8 ∣ q) (m : ℕ) :
    (fiber q (180180*m)).card = (fiber q 180180).card * m := by
  have move (k l : ℕ) (nk : ¬4 ∣ k) : ord (k+180180*l) = ord k := by
    induction l with
    | zero => simp
    | succ l ih => rw [Nat.mul_succ,← add_assoc,same _ (by omega),ih]
  exact blocks_aux q h m 180180 (by decide) move (by decide)

def cost (q : ℕ) := if 8 ∣ q then q.totient*3/4 else q.totient

lemma count_short (Q : Finset ℕ) :
    (short Q).card ≤ ∑ q ∈ (720720 : ℕ).divisors ∩ Q, cost q := by
  have H : ∀ k ∈ short Q, ord k ∈ (720720 : ℕ).divisors ∩ Q := by
    intro k hk
    exact mem_inter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k 720720),by decide⟩,(mem_filter.mp (mem_filter.mp hk).1).2⟩
  rw [card_eq_sum_card_fiberwise H]
  apply sum_le_sum
  intro q hq
  have d := Nat.dvd_of_mem_divisors (mem_inter.mp hq).1
  have big : (fiber q 720720).card ≤ q.totient := by
    have e := Nat.totient_div_of_dvd (Nat.div_dvd_of_dvd d)
    rw [Nat.div_div_self d (by decide)] at e
    rw [e]
    apply card_le_card
    intro k hk
    obtain ⟨hb,h⟩ := mem_filter.mp hk
    apply mem_filter.mpr
    refine ⟨hb,?_⟩
    unfold ord at h
    rw [← h,Nat.gcd_comm 720720 k]
    exact (Nat.div_div_self (Nat.gcd_dvd_right k 720720) (by decide)).symm
  unfold cost
  split
  next a =>
    apply le_trans (b := (fiber q 540540).card)
    · apply card_le_card
      intro k hk
      obtain ⟨hb,e⟩ := mem_filter.mp hk
      have v := (mem_filter.mp hb).2
      have u := high k (by rw [e]; exact a)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),e⟩
    have u := four_blocks q a 3
    have v := four_blocks q a 4
    norm_num at u v
    omega
  next =>
    apply le_trans _ big
    apply card_le_card
    intro k hk
    obtain ⟨hb,e⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,e⟩
#print axioms short_rank
#print axioms count_short

end
end FVLT.GridFourier.Mixed
