import MixedLimit
namespace FVLT.GridFourier.Mixed
open FVLT.Mask Finset Module
noncomputable section
open scoped Classical
set_option maxRecDepth 3000
set_option maxHeartbeats 1500000

def ix (j : ℕ) : Fin 240240 := ⟨(2*(j/6) + if j%6 = 1 then 0 else 1)%240240, by omega⟩
def loc (i : Fin 240240) := 6*(i.val/2) + if i.val%2 = 0 then 1 else 5

lemma at_loc (i : Fin 240240) :
    Core (loc i) ∧ 0 < loc i ∧ loc i ≤ 720720 ∧ ix (loc i) = i := by
  unfold Core ix loc
  refine ⟨?_,?_,?_,Fin.ext ?_⟩ <;> try simp only
  all_goals split_ifs <;> omega

lemma at_ix {j : ℕ} (hj : Core j) (b : j ≤ 720720) : loc (ix j) = j := by
  unfold Core at hj
  unfold loc ix
  dsimp only
  split_ifs <;> omega

abbrev DataVec := Fin 240240 → ℂ
def extend (v : DataVec) := probe (fun j => v (ix j))
def readCore (x : ℕ → ℂ) : DataVec := fun i => x (loc i)

lemma restore {x : ℕ → ℂ} (r : Rules 60060 x) (n : ℕ)
    (p : 0 < n) (b : n ≤ 720720) : extend (readCore x) n = x n := by
  have s := laws (fun j => readCore x (ix j))
  unfold extend
  by_cases h : Supported n
  · obtain ⟨j,hj,e⟩ := h
    have a := values (fun j => readCore x (ix j)) j hj
    have u : readCore x (ix j) = x j := by
      unfold readCore
      rw [at_ix hj (by omega)]
    rcases e with rfl|rfl|rfl|rfl
    · exact a.1.trans u
    · rw [a.2.1,u,r.twice j hj b]
    · rw [a.2.2.1,u,r.thrice j hj b]
    · rw [a.2.2.2,u,r.six j hj b]
  rw [s.off n p b h,r.off n p b h]

def bins (Q : Finset ℕ) := (range 720720).filter fun k => 720720 / Nat.gcd k 720720 ∈ Q

def sample (N : ℕ) {ι : Type} (ζ : ℂ) (freq : ι → ℕ) : DataVec →ₗ[ℂ] (ι → ℂ) where
  toFun v k := coeff N ζ (fun i => extend v (i+1)) (freq k)
  map_add' v w := by
    funext k
    simp only [coeff,Pi.add_apply,← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    unfold extend probe piece
    simp only [Pi.add_apply, ← add_div]
    split_ifs <;> ring
  map_smul' c v := by
    funext k
    simp only [coeff,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro n _
    unfold extend probe piece
    simp only [Pi.smul_apply,smul_eq_mul]
    split_ifs <;> ring

def measure (ζ : ℂ) (Q : Finset ℕ) := sample 720720 ζ (fun k : ↥(bins Q) => k.val)

lemma sample_eval (N : ℕ) {ι : Type} (ζ : ℂ) (freq : ι → ℕ) (v : DataVec) (k : ι) :
    sample N ζ freq v k = coeff N ζ (fun i => extend v (i+1)) (freq k) := rfl

lemma coeff_congr {N : ℕ} (ζ : ℂ) (k : ℕ) (x y : ℕ → ℂ) (h : ∀ i < N, x i = y i) :
    coeff N ζ x k = coeff N ζ y k := by
  unfold coeff
  apply sum_congr rfl
  intro i hi
  rw [h i (mem_range.mp hi)]

theorem recovery_iff (ζ : ℂ) (Q : Finset ℕ) :
    FullSufficient ζ Q ↔ Function.Injective (measure ζ Q) := by
  constructor
  · intro ok v w e
    have a := ok (extend v) (extend w) (laws _) (laws _) (by
      intro k b h
      have H := congrFun e (⟨k,mem_filter.mpr ⟨mem_range.mpr b,h⟩⟩ : ↥(bins Q))
      unfold measure at H
      rw [sample_eval,sample_eval] at H
      exact H)
    funext i
    obtain ⟨c,p,b,r⟩ := at_loc i
    specialize a (loc i) p b
    unfold extend at a
    rw [(values _ _ c).1,(values _ _ c).1,r] at a
    exact a
  · intro inj x y rx ry agree n p b
    have e : readCore x = readCore y := by
      apply inj
      funext k
      obtain ⟨bk,hk⟩ := mem_filter.mp k.property
      have u (f : ℕ → ℂ) (h : Rules 60060 f) :
          measure ζ Q (readCore f) k = coeff 720720 ζ (fun i => f (i+1)) k.val := by
        unfold measure
        rw [sample_eval]
        apply coeff_congr
        intro i hi
        exact restore h _ (by omega) (by omega)
      rw [u x rx,u y ry]
      exact agree _ (mem_range.mp bk) hk
    rw [← restore rx n p b,← restore ry n p b,e]

theorem full_rank_iff (ζ : ℂ) (Q : Finset ℕ) :
    FullSufficient ζ Q ↔ finrank ℂ (LinearMap.range (measure ζ Q)) = 240240 := by
  rw [recovery_iff,← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero]
  have h := (measure ζ Q).finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin] at h
  omega

theorem necessary_bins {ζ : ℂ} {Q : Finset ℕ} (ok : FullSufficient ζ Q) :
    240240 ≤ (bins Q).card := by
  have h := LinearMap.finrank_le_finrank_of_injective ((recovery_iff ζ Q).mp ok)
  simpa only [finrank_pi,Fintype.card_fin,Fintype.card_coe] using h

#print axioms full_rank_iff
#print axioms necessary_bins
end
end FVLT.GridFourier.Mixed
