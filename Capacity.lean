import Critical
namespace FVLT.GridFourier
open Finset FVLT.Mask
theorem all_count : (720720 : ℕ).divisors.card = 240 := by
  rw [Nat.card_divisors (by decide),show 720720 = 2^4*3^2*5*7*11*13 by decide]
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  simp (disch := decide) only [Nat.primeFactors_mul, Nat.primeFactors_pow,
    Nat.factorization_mul,p2.factorization_pow,p3.factorization_pow,
    p2.primeFactors,p3.primeFactors,p5.primeFactors,p7.primeFactors,p11.primeFactors,p13.primeFactors,
    p5.factorization,p7.factorization,p11.factorization,p13.factorization]
  norm_num [Finset.union_singleton,Finsupp.single_apply]
theorem short_count : (60060 : ℕ).divisors.card = 96 := by
  rw [Nat.card_divisors (by decide),show 60060 = 2^2*3^1*5*7*11*13 by decide]
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have p11 : Nat.Prime 11 := by decide
  have p13 : Nat.Prime 13 := by decide
  simp (disch := decide) only [Nat.primeFactors_mul, Nat.primeFactors_pow,
    Nat.factorization_mul,p2.factorization_pow,p3.factorization_pow,
    p2.primeFactors,p3.primeFactors,p5.primeFactors,p7.primeFactors,p11.primeFactors,p13.primeFactors,
    p5.factorization,p7.factorization,p11.factorization,p13.factorization]
  norm_num [Finset.union_singleton,Finsupp.single_apply]
noncomputable section

def kept : Finset ℕ := (60060 : ℕ).divisors.image (fun d => 360360/d)

theorem kept_size : kept.card = 96 := by
  unfold kept
  rw [card_image_iff.mpr,short_count]
  intro a ha b hb hab
  have ha' := dvd_trans (Nat.mem_divisors.mp ha).1 (by decide : 60060 ∣ 360360)
  have hb' := dvd_trans (Nat.mem_divisors.mp hb).1 (by decide : 60060 ∣ 360360)
  change 360360/a = 360360/b at hab
  rw [← Nat.div_div_self ha' (by decide),hab,Nat.div_div_self hb' (by decide)]

theorem hidden_count : ((720720 : ℕ).divisors \ kept).card = 144 := by
  have sub : kept ⊆ (720720 : ℕ).divisors := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    have dv := dvd_trans (Nat.mem_divisors.mp hd).1 (by decide : 60060 ∣ 360360)
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd dv) (by decide : 360360 ∣ 720720), by decide⟩
  rw [card_sdiff_of_subset sub, all_count,kept_size]

def Sufficient (ζ : ℂ) (Q : Finset ℕ) := ∀ x y : ℕ → ℂ, Rules 60060 x → Rules 60060 y →
  (∀ k < 360360, sector k ∈ Q → coeff 360360 ζ (fold x) k = coeff 360360 ζ (fold y) k) →
  ∀ n, 0 < n → n ≤ 720720 → x n = y n

theorem sufficient_kept {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360) : Sufficient ζ kept := by
  intro x y rx ry eq
  apply recover144 hz rx ry
  intro k b vk
  apply eq k b
  exact mem_image.mpr ⟨Nat.gcd k 60060,
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,by decide⟩,by simp only [sector,gcd_short k vk]⟩

def tag (q : ℕ) := Nat.gcd (360360/q) 60060

lemma tag_eq (k : ℕ) : tag (sector k) = Nat.gcd k 60060 := by
  unfold tag sector
  rw [Nat.div_div_self (Nat.gcd_dvd_right _ _) (by decide),Nat.gcd_assoc,
    Nat.gcd_eq_right (by decide : 60060 ∣ 360360)]

/-- Applies even if the retained sectors are swapped for other even-grid sectors. -/
theorem even_lower {ζ : ℂ} (hz : IsPrimitiveRoot ζ 360360)
    {Q : Finset ℕ} (ok : Sufficient ζ Q) : 96 ≤ Q.card := by
  have sub : (60060 : ℕ).divisors ⊆ Q.image tag := by
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    by_contra missing
    have same : ∀ k < 360360, sector k ∈ Q →
        coeff 360360 ζ (fold (comb (ζ^d))) k = coeff 360360 ζ (fold (fun _ => 0)) k := by
      intro k _ hk
      have ne : k%60060 ≠ d%60060 := by
        intro e
        apply missing
        refine mem_image.mpr ⟨sector k,hk,?_⟩
        rw [tag_eq,Nat.gcd_comm k,Nat.gcd_rec 60060 k,e,
          ← Nat.gcd_rec 60060 d,Nat.gcd_eq_right dv]
      rw [comb_coeff hz,ite_eq_right ne]
      simp [coeff,fold]
    have h := ok _ _ (comb_rules _) (by constructor <;> intros <;> simp) same
      360361 (by decide) (by decide)
    norm_num [comb] at h
  rw [← short_count]
  exact (card_le_card sub).trans card_image_le

theorem full_to_even {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) (x : ℕ → ℂ) (k : ℕ) :
    coeff 720720 ζ (fun i => x (i+1)) (2*k) = coeff 360360 (ζ^2) (fold x) k := by
  have e : (ζ^(2*k))^360360 = 1 := by
    rw [← pow_mul,show 2*k*360360 = 720720*k by omega,pow_mul,hz.pow_eq_one,one_pow]
  unfold coeff
  rw [show 720720 = 360360 + 360360 by decide,sum_range_add,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold fold
  dsimp only
  rw [pow_add,e,one_mul,← pow_mul ζ 2 k,add_div,show 360360+i+1=i+1+360360 by omega]

theorem full_sector (k : ℕ) : 720720 / Nat.gcd (2*k) 720720 = sector k := by
  rw [show 720720 = 2*360360 by decide,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ (by decide)]
  rfl

def FullSufficient (ζ : ℂ) (Q : Finset ℕ) := ∀ x y : ℕ → ℂ, Rules 60060 x → Rules 60060 y →
  (∀ k < 720720, 720720 / Nat.gcd k 720720 ∈ Q →
   coeff 720720 ζ (fun i => x (i+1)) k = coeff 720720 ζ (fun i => y (i+1)) k) →
  ∀ n, 0 < n → n ≤ 720720 → x n = y n

lemma root_half {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) : IsPrimitiveRoot (ζ^2) 360360 := by
  refine ⟨by rw [← pow_mul]; exact hz.pow_eq_one, ?_⟩
  intro a ha
  rw [← pow_mul] at ha
  have h := hz.dvd_of_pow_eq_one _ ha
  omega

theorem full_recovery {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) : FullSufficient ζ kept := by
  intro x y rx ry h
  apply sufficient_kept (root_half hz) x y rx ry
  intro k b hk
  rw [← full_to_even hz,← full_to_even hz]
  exact h _ (by omega) (by rw [full_sector]; exact hk)

theorem at_most_144 {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720) {Q : Finset ℕ}
    (even : ∀ q ∈ Q, q ∣ 360360) (ok : FullSufficient ζ Q) :
    ((720720 : ℕ).divisors \ Q).card ≤ 144 := by
  have sub : Q ⊆ (720720 : ℕ).divisors := by
    intro q hq
    exact Nat.mem_divisors.mpr ⟨dvd_trans (even q hq) (by decide : 360360 ∣ 720720), by decide⟩
  have lower : 96 ≤ Q.card := by
    apply even_lower (root_half hz)
    intro x y rx ry h
    apply ok x y rx ry
    intro k b hk
    have eq := even _ hk
    obtain ⟨m,hm⟩ := eq
    have dv := Nat.gcd_dvd_right k 720720
    have d : 2 ∣ Nat.gcd k 720720 := by
      have u := Nat.div_mul_cancel dv
      have pos : 0 < 720720 / Nat.gcd k 720720 := Nat.div_pos
        (Nat.le_of_dvd (by decide) dv) (Nat.gcd_pos_of_pos_right _ (by decide))
      refine ⟨m,mul_left_cancel₀ pos.ne' ?_⟩
      rw [u,mul_left_comm,← hm]
      decide
    obtain ⟨t,rfl⟩ := dvd_trans d (Nat.gcd_dvd_left k 720720)
    rw [full_sector] at hk
    rw [full_to_even hz,full_to_even hz]
    exact h t (by omega) hk
  rw [card_sdiff_of_subset sub,all_count]
  omega

#print axioms full_recovery
#print axioms at_most_144
#print axioms hidden_count
#print axioms sufficient_kept
#print axioms even_lower
#print axioms full_to_even
end
end FVLT.GridFourier
