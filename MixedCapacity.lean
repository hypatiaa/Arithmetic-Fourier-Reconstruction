import SectorBudget
namespace FVLT.GridFourier.Mixed
open Finset
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
theorem at_most_206 {ζ : ℂ} (hz : IsPrimitiveRoot ζ 720720)
    {Q : Finset ℕ} (ok : FullSufficient ζ Q) (hide : ∀ q ∈ Q, ¬144 ∣ q) :
    ((720720 : ℕ).divisors \ Q).card ≤ 206 := by
  classical
  let S := (720720 : ℕ).divisors ∩ Q
  have need : 240240 ≤ ∑ q ∈ S, Nat.totient q := (necessary_bins ok).trans (count_bins Q)
  have exists_rep : ∀ d ∈ tags, ∃ q ∈ S, tag q = d ∧
      (360360 ∈ S → tag 360360 = d → q = 360360) := by
    intro d hd
    by_cases h : 360360 ∈ S ∧ tag 360360 = d
    · exact ⟨360360,h.1,h.2,fun _ _ => rfl⟩
    obtain ⟨q,hq,e⟩ := mem_image.mp (required hz ok hd)
    exact ⟨q,hq,e,fun a b => (h ⟨a,b⟩).elim⟩
  choose! f hf using exists_rep
  let R := tags.image f
  have inj : Set.InjOn f ↑tags := by
    intro i hi j hj h
    exact (hf i hi).2.1.symm.trans ((congrArg tag h).trans (hf j hj).2.1)
  have sub : R ⊆ S := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    exact (hf d hd).1
  have first : ∑ q ∈ R, Nat.totient q ≤ 180180 := by
    unfold R
    rw [sum_image inj]
    have total : ∑ d ∈ tags, weight d = 180180 := by decide
    rw [← total]
    apply sum_le_sum
    intro d hd
    obtain ⟨a,b⟩ := mem_inter.mp (hf d hd).1
    exact (limits _ a (hide _ b)).1.trans_eq (congrArg weight (hf d hd).2.1)
  have rest : ∑ q ∈ S \ R, Nat.totient q ≤ (S \ R).card * 46080 := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q hq
    obtain ⟨a,b⟩ := mem_sdiff.mp hq
    obtain ⟨c,d⟩ := mem_inter.mp a
    apply (limits _ c (hide _ d)).2
    intro e
    subst q
    apply b
    have t : tag 360360 ∈ tags := by decide
    exact mem_image.mpr ⟨_,t,(hf _ t).2.2 a rfl⟩
  rw [card_sdiff_of_subset sub] at rest
  have size : R.card = 32 := (card_image_of_injOn inj).trans (by decide : tags.card = 32)
  have costs := sum_sdiff sub (f := Nat.totient)
  have c : ((720720 : ℕ).divisors \ Q).card + S.card = 240 :=
    (card_sdiff_add_card_inter _ _).trans all_count
  omega
#print axioms at_most_206
end FVLT.GridFourier.Mixed
