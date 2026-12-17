import FoldReview
import Sweep
namespace Sweep
open Sixth ZMod Finset
noncomputable section
set_option maxHeartbeats 230000
set_option Elab.async false

def sign (b : Bool) (x : ℝ) : ℝ := if b then x else -x
def sample (x : ℕ → ℝ) (i : ℕ) : ℝ :=
  if off i then 0 else sign (orient i true) (x (addr i))
def signalR (x : ℕ → ℝ) (i : G) : ℂ := sample x i.val
def referenceR (j : ℕ) : ℝ := target j
def bounded (x : ℕ → ℝ) := ∀ j < size, core j = true → -1 ≤ x j ∧ x j ≤ 1
def agrees (x : ℕ → ℝ) := ∀ k : G, 6 < Nat.gcd k.val size →
    dft (signalR x) k = dft (signalR referenceR) k
def safe (x : ℕ → ℝ) (a : State) :=
  ∀ j < size, core j = true → ∀ b, known a j b = true → sign b (x j - referenceR j) ≤ 0

lemma addr_ok {i : ℕ} (hi : i < size) (h : off i = false) :
    addr i < size ∧ core (addr i) = true := by
  simp [addr,core,factor,off] at *
  split_ifs <;> omega

lemma look {n : ℕ} (f : Fin n → Bool × Bool) (j : ℕ) (hj : j < n) (b : Bool) :
    known (Array.ofFn f) j b = if b then (f ⟨j,hj⟩).1 else (f ⟨j,hj⟩).2 := by
  simp [known,hj]

lemma init_aux (n : ℕ) (v : ℕ → ℤ) (j : ℕ) (hj : j < n) (c : core j = true)
    (b : Bool) (x : ℝ) (hx : -1 ≤ x ∧ x ≤ 1)
    (h : known (Array.ofFn fun i : Fin n =>
      if core i.val then (v i.val == 1,v i.val == -1) else (true,true)) j b = true) :
    sign b (x - (v j : ℝ)) ≤ 0 := by
  rw [look _ j hj] at h
  cases b <;> simp [c,sign] at h ⊢ <;> rw [h] <;> push_cast <;> linarith

lemma initial {x : ℕ → ℝ} (hx : bounded x) : safe x start :=
  fun j hj c b h => init_aux size target j hj c b (x j) (hx j hj c) h

lemma use_safe {x : ℕ → ℝ} {a : State} (ha : safe x a)
    (b : Bool) (i : ℕ) (hi : i < size) (k : covered a b i = true) :
    sign b (sample x i - sample referenceR i) ≤ 0 := by
  by_cases h : off i = true
  · simp [sample,h,sign]
  obtain ⟨h1,h2⟩ := addr_ok hi (by simpa using h)
  have p := ha _ h1 h2 (orient i b) (by simpa [covered,h] using k)
  have f : off i = false := by simpa using h
  by_cases t : (factor i == 2 || factor i == 3) = true <;> cases b <;>
    simp only [sample,f,Bool.false_eq_true,ite_false,orient,sign,t,ite_true,Bool.not_false,Bool.not_true] at p ⊢ <;> linarith

lemma row_sum {x : ℕ → ℝ} (hx : agrees x) (i : ℕ) (hi : i < size)
    (d : ℕ) (hd : d ∈ ds) :
    sample x i - sample referenceR i +
      ∑ k ∈ range (d-1), (sample x ((i+(k+1)*(size/d))%size) -
        sample referenceR ((i+(k+1)*(size/d))%size)) = 0 := by
  have facts : ∀ u ∈ ds, u ∣ size ∧ 6 < u := by decide
  obtain ⟨dv,big⟩ := facts d hd
  have eq := congrFun (FoldReview.fold_agreement _ _ d dv big hx) (i : G)
  have val (j : ℕ) : ((i : G) + (j : G) * ↑(size/d)).val = (i+j*(size/d))%size := by
    rw [← Nat.cast_mul,← Nat.cast_add,ZMod.val_natCast]
  simp only [FoldReview.orbit,Finset.sum_apply,shiftF,signalR,val] at eq
  have re := congrArg Complex.re eq
  simp only [Complex.re_sum,Complex.ofReal_re] at re
  have zz := sub_eq_zero.mpr re
  rw [← sum_sub_distrib,show d = d-1+1 by omega] at zz
  rw [sum_range_succ',show d-1+1=d by omega,zero_mul,add_zero,Nat.mod_eq_of_lt hi,add_comm] at zz
  exact zz

lemma force_safe {x : ℕ → ℝ} {a : State} (ha : safe x a) (hx : agrees x)
    (j : ℕ) (hj : j < size) (c : core j = true) (b : Bool) (e : force a j b = true) :
    sign b (x j - referenceR j) ≤ 0 := by
  simp only [force,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq] at e
  rcases e with h | ⟨t,_,⟨⟨hi,ho⟩,ad⟩,d,hd,r⟩
  · exact ha j hj c b h
  have E := row_sum hx _ hi d hd
  have other (k : ℕ) (hk : k ∈ range (d-1)) :
      sign (!(orient (t*j) b)) (sample x ((t*j+(k+1)*(size/d))%size) -
      sample referenceR ((t*j+(k+1)*(size/d))%size)) ≤ 0 :=
    use_safe ha _ _ (Nat.mod_lt _ (by decide))
      (List.all_eq_true.mp r k (List.mem_range.mpr (mem_range.mp hk)))
  have p := sum_nonpos other
  have eq : sign (orient (t*j) b) (sample x (t*j) - sample referenceR (t*j)) =
      sign b (x j - referenceR j) := by
    have o : off (t*j) = false := by simpa using ho
    by_cases u : (factor (t*j) == 2 || factor (t*j) == 3) = true <;> cases b <;>
      simp [sample,o,ad,orient,u,sign] <;> ring
  rw [← eq]
  cases u : orient (t*j) b <;> simp only [u,sign,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,ite_true,ite_false,sum_neg_distrib] at p ⊢ <;> linarith

lemma advance {x : ℕ → ℝ} {a : State} (ha : safe x a) (hx : agrees x) :
    safe x (next a) := by
  intro j hj c b e
  apply force_safe ha hx j hj c b
  unfold next at e
  rw [look _ j hj] at e
  cases b <;> simpa [c] using e

theorem unique_of_closed {x : ℕ → ℝ} (h : bounded x) (hx : agrees x)
    (n : ℕ) (done : unresolved (run n).1 = 0) : signalR x = signalR referenceR := by
  have bound : safe x (run n).1 :=
    invariant (safe x) start next (initial h) (fun _ ha => advance ha hx) n
  funext i
  unfold signalR sample
  split
  · rfl
  next ho =>
    obtain ⟨hi,c⟩ := addr_ok (show i.val < size from i.val_lt) (by simpa using ho)
    obtain ⟨l,r⟩ := closed _ done _ hi
    have p := bound _ hi c true l
    have q := bound _ hi c false r
    simp [sign] at p q
    rw [le_antisymm p q]
#print axioms unique_of_closed
end
end Sweep
