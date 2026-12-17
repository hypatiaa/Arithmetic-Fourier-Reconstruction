import QuarterRank
namespace FVLT.GridFourier.Mixed
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
def ceiling (d : ℕ) : ℕ := if d = 1 then 12 else if d = 5 then 48 else if d = 7 then 72 else if d = 11 then 120 else if d = 13 then 144 else if d = 35 then 288 else if d = 55 then 480 else if d = 65 then 576 else if d = 77 then 720 else if d = 91 then 864 else if d = 143 then 1440 else if d = 385 then 2880 else if d = 455 then 3456 else if d = 715 then 5760 else if d = 1001 then 8640 else if d = 5005 then 34560 else if d = 8 then 18 else if d = 40 then 72 else if d = 56 then 108 else if d = 88 then 180 else if d = 104 then 216 else if d = 280 then 432 else if d = 440 then 720 else if d = 520 then 864 else if d = 616 then 1080 else if d = 728 then 1296 else if d = 1144 then 2160 else if d = 3080 then 4320 else if d = 3640 then 5184 else if d = 5720 then 8640 else if d = 8008 then 12960 else if d = 40040 then 51840 else 0

lemma sharp_limits (q : ℕ) (hq : q ∈ (720720 : ℕ).divisors) (hide : ¬144 ∣ q) :
    cost q ≤ ceiling (tag q) ∧ (q ≠ 360360 → q ≠ 180180 → cost q ≤ 17280 + (if q = 240240 then 17280 else 0)) := by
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
      (¬144 ∣ product y → (if 8 ∣ product y then y.1.2*y.2.2*3/4 else y.1.2*y.2.2) ≤ ceiling (tag (product y)) ∧
       (product y ≠ 360360 → product y ≠ 180180 → (if 8 ∣ product y then y.1.2*y.2.2*3/4 else y.1.2*y.2.2) ≤ 17280 + (if product y = 240240 then 17280 else 0))) := by decide
  obtain ⟨a,b⟩ := mem_product.mp hx
  have e : (product x).totient = x.1.2*x.2.2 := by
    unfold product
    rw [Nat.totient_mul (h x hx).1,base_ok _ a,oddParts_ok _ b]
  unfold cost
  rw [e]
  exact (h x hx).2 hide
theorem at_most_203 {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720)
    {Q : Finset ℕ} (ok : FullSufficient ζ Q) (hide : ∀ q ∈ Q, ¬144 ∣ q) :
    ((720720 : ℕ).divisors \ Q).card ≤ 203 := by
  classical
  let S := (720720 : ℕ).divisors ∩ Q
  have need : 240240 ≤ ∑ q ∈ S, cost q := (short_rank hz ok).trans (count_short Q)
  have exists_rep : ∀ d ∈ tags, ∃ q ∈ S, tag q = d ∧
      (360360 ∈ S → tag 360360 = d → q = 360360) ∧
      (180180 ∈ S → tag 180180 = d → q = 180180) := by
    intro d hd
    have ne : tag 360360 ≠ tag 180180 := by decide
    by_cases h : 360360 ∈ S ∧ tag 360360 = d
    · exact ⟨360360,h.1,h.2,fun _ _ => rfl,fun _ e => (ne (h.2.trans e.symm)).elim⟩
    by_cases g : 180180 ∈ S ∧ tag 180180 = d
    · exact ⟨180180,g.1,g.2,fun a b => (h ⟨a,b⟩).elim,fun _ _ => rfl⟩
    obtain ⟨q,hq,e⟩ := mem_image.mp (required hz ok hd)
    exact ⟨q,hq,e,fun a b => (h ⟨a,b⟩).elim,fun a b => (g ⟨a,b⟩).elim⟩
  choose! f hf using exists_rep
  let R := tags.image f
  have inj : Set.InjOn f ↑tags := by
    intro i hi j hj h
    exact (hf i hi).2.1.symm.trans ((congrArg tag h).trans (hf j hj).2.1)
  have sub : R ⊆ S := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact (hf d hd).1
  have first : ∑ q ∈ R, cost q ≤ 150150 := by
    unfold R
    rw [sum_image inj]
    have total : ∑ d ∈ tags, ceiling d = 150150 := by decide
    rw [← total]
    apply sum_le_sum
    intro d hd
    obtain ⟨a,b⟩ := mem_inter.mp (hf d hd).1
    exact (sharp_limits _ a (hide _ b)).1.trans_eq (congrArg ceiling (hf d hd).2.1)
  have rest : ∑ q ∈ S \ R, cost q ≤ (S \ R).card * 17280 + 17280 := by
    apply le_trans (b := ∑ q ∈ S \ R, (17280 + if q = 240240 then 17280 else 0))
    · apply sum_le_sum
      intro q hq
      obtain ⟨a,b⟩ := mem_sdiff.mp hq
      obtain ⟨c,d⟩ := mem_inter.mp a
      apply (sharp_limits _ c (hide _ d)).2
      · intro e
        subst q
        apply b
        have t : tag 360360 ∈ tags := by decide
        exact mem_image.mpr ⟨_,t,(hf _ t).2.2.1 a rfl⟩
      · intro e
        subst q
        apply b
        have t : tag 180180 ∈ tags := by decide
        exact mem_image.mpr ⟨_,t,(hf _ t).2.2.2 a rfl⟩
    rw [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq']
    split <;> omega
  rw [card_sdiff_of_subset sub] at rest
  have size : R.card = 32 := (card_image_of_injOn inj).trans (by decide : tags.card = 32)
  have costs := sum_sdiff sub (f := cost)
  have c : ((720720 : ℕ).divisors \ Q).card + S.card = 240 :=
    (card_sdiff_add_card_inter _ _).trans all_count
  omega
#print axioms at_most_203
end FVLT.GridFourier.Mixed
