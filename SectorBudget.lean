import FourierRank
namespace FVLT.GridFourier.Mixed
open Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

lemma count_bins (Q : Finset ℕ) :
    (bins Q).card ≤ ∑ q ∈ (720720 : ℕ).divisors ∩ Q, q.totient := by
  let f (k : ℕ) := 720720 / Nat.gcd k 720720
  have H : ∀ k ∈ bins Q, f k ∈ (720720 : ℕ).divisors ∩ Q := by
    intro k hk
    exact mem_inter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k 720720),by decide⟩,(mem_filter.mp hk).2⟩
  rw [card_eq_sum_card_fiberwise H]
  apply sum_le_sum
  intro q hq
  have d := Nat.dvd_of_mem_divisors (mem_inter.mp hq).1
  have e := Nat.totient_div_of_dvd (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (by decide)] at e
  rw [e]
  apply card_le_card
  intro k hk
  obtain ⟨hb,h⟩ := mem_filter.mp hk
  apply mem_filter.mpr
  refine ⟨(mem_filter.mp hb).1,?_⟩
  rw [← h,Nat.gcd_comm 720720 k]
  exact (Nat.div_div_self (Nat.gcd_dvd_right k 720720) (by decide)).symm

def base : Finset (ℕ × ℕ) := {(1,1),(2,1),(4,2),(8,4),(16,8),(3,2),(6,2),(12,4),(24,8),(48,16),(9,6),(18,6),(36,12),(72,24),(144,48)}
lemma base_ok : ∀ x ∈ base, x.1.totient = x.2 := by
  intro x h
  simp only [base,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Nat.totient (1) = 1
    exact Nat.totient_one
  · change Nat.totient (2^1) = 1
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 1)]
    decide
  · change Nat.totient (2^2) = 2
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2)]
    decide
  · change Nat.totient (2^3) = 4
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 3)]
    decide
  · change Nat.totient (2^4) = 8
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4)]
    decide
  · change Nat.totient (3^1) = 2
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)]
    decide
  · change Nat.totient (2^1*3^1) = 2
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)]
    decide
  · change Nat.totient (2^2*3^1) = 4
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)]
    decide
  · change Nat.totient (2^3*3^1) = 8
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 3),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)]
    decide
  · change Nat.totient (2^4*3^1) = 16
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 1)]
    decide
  · change Nat.totient (3^2) = 6
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
    decide
  · change Nat.totient (2^1*3^2) = 6
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
    decide
  · change Nat.totient (2^2*3^2) = 12
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 2),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
    decide
  · change Nat.totient (2^3*3^2) = 24
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 3),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
    decide
  · change Nat.totient (2^4*3^2) = 48
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 2) (by decide : 0 < 4),Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 2)]
    decide
def oddParts : Finset (ℕ × ℕ) := {(1,1),(5,4),(7,6),(11,10),(13,12),(35,24),(55,40),(65,48),(77,60),(91,72),(143,120),(385,240),(455,288),(715,480),(1001,720),(5005,2880)}
lemma oddParts_ok : ∀ x ∈ oddParts, x.1.totient = x.2 := by
  intro x h
  simp only [oddParts,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Nat.totient (1) = 1
    exact Nat.totient_one
  · change Nat.totient (5^1) = 4
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1)]
    decide
  · change Nat.totient (7^1) = 6
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1)]
    decide
  · change Nat.totient (11^1) = 10
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1)]
    decide
  · change Nat.totient (13^1) = 12
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*7^1) = 24
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*11^1) = 40
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*13^1) = 48
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (7^1*11^1) = 60
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1)]
    decide
  · change Nat.totient (7^1*13^1) = 72
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (11^1*13^1) = 120
    rw [Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*7^1*11^1) = 240
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*7^1*13^1) = 288
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*11^1*13^1) = 480
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (7^1*11^1*13^1) = 720
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide
  · change Nat.totient (5^1*7^1*11^1*13^1) = 2880
    rw [Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_mul (by decide),Nat.totient_prime_pow (by decide : Nat.Prime 5) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 7) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 11) (by decide : 0 < 1),Nat.totient_prime_pow (by decide : Nat.Prime 13) (by decide : 0 < 1)]
    decide

def weight (d : ℕ) : ℕ := if d = 1 then 12 else if d = 5 then 48 else if d = 7 then 72 else if d = 11 then 120 else if d = 13 then 144 else if d = 35 then 288 else if d = 55 then 480 else if d = 65 then 576 else if d = 77 then 720 else if d = 91 then 864 else if d = 143 then 1440 else if d = 385 then 2880 else if d = 455 then 3456 else if d = 715 then 5760 else if d = 1001 then 8640 else if d = 5005 then 34560 else if d = 8 then 24 else if d = 40 then 96 else if d = 56 then 144 else if d = 88 then 240 else if d = 104 then 288 else if d = 280 then 576 else if d = 440 then 960 else if d = 520 then 1152 else if d = 616 then 1440 else if d = 728 then 1728 else if d = 1144 then 2880 else if d = 3080 then 5760 else if d = 3640 then 6912 else if d = 5720 then 11520 else if d = 8008 then 17280 else if d = 40040 then 69120 else 0

def grid := base ×ˢ oddParts
def product (x : (ℕ × ℕ) × (ℕ × ℕ)) := x.1.1*x.2.1
lemma limits (q : ℕ) (hq : q ∈ (720720 : ℕ).divisors) (hide : ¬144 ∣ q) :
    q.totient ≤ weight (tag q) ∧ (q ≠ 360360 → q.totient ≤ 46080) := by
  have cover : grid.image product = (720720 : ℕ).divisors := by
    apply eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      exact Nat.mem_divisors.mpr ⟨(show ∀ x ∈ grid, product x ∣ 720720 by decide) x hx,by decide⟩
    · rw [all_count]
      decide
  rw [← cover] at hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
  have h : ∀ y ∈ grid, Nat.Coprime y.1.1 y.2.1 ∧
      (¬144 ∣ product y → y.1.2*y.2.2 ≤ weight (tag (product y)) ∧
       (product y ≠ 360360 → y.1.2*y.2.2 ≤ 46080)) := by decide
  obtain ⟨a,b⟩ := mem_product.mp hx
  have e : (product x).totient = x.1.2*x.2.2 := by
    unfold product
    rw [Nat.totient_mul (h x hx).1,base_ok _ a,oddParts_ok _ b]
  rw [e]
  exact (h x hx).2 hide
end FVLT.GridFourier.Mixed
