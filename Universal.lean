import Enclosure
namespace Sweep
open Sixth ZMod
noncomputable section

/-- FVLT's integer witness belongs to the same bounded real model used for local uniqueness. -/
theorem cast_bounded {v : ℕ → ℤ} (h : allowed v) : bounded (fun j => v j) := by
  intro j _ _
  dsimp only
  obtain ⟨a,b⟩ := (h j).1
  constructor
  · exact_mod_cast a
  · exact_mod_cast b

theorem cast_signal {v : ℕ → ℤ} (h : allowed v) :
    signalR (fun j => v j) = Sixth.signal v := by
  have two (i : ℕ) (p : i%2 = 0) : v i = if (i/2)%2 = 0 then 0 else -v (i/2) := by
    have e := (h (i/2)).2.1
    rwa [show 2*(i/2) = i by omega] at e
  have three (i : ℕ) (p : i%3 = 0) : v i = if (i/3)%3 = 0 then 0 else -v (i/3) := by
    have e := (h (i/3)).2.2
    rwa [show 3*(i/3) = i by omega] at e
  funext k
  change (sample (fun j => v j) k.val : ℂ) = (v k.val : ℂ)
  generalize k.val = i
  by_cases h4 : i%4 = 0
  · have z : v i = 0 := by rw [two i (by omega),ite_eq_left (by omega)]
    simp [sample,off,h4,z]
  by_cases h9 : i%9 = 0
  · have z : v i = 0 := by rw [three i (by omega),ite_eq_left (by omega)]
    simp [sample,off,h9,z]
  by_cases a : i%2 = 0
  · have e : v i = -v (i/2) := by rw [two i a,ite_eq_right (by omega)]
    by_cases b : i%3 = 0
    · have f : v i = v (i/6) := by
        rw [e,three (i/2) (by omega),ite_eq_right (by omega),neg_neg,Nat.div_div_eq_div_mul]
      simp [sample,off,h4,h9,sign,orient,addr,factor,a,b,f]
    · simp [sample,off,h4,h9,sign,orient,addr,factor,a,b,e]
  · by_cases b : i%3 = 0
    · have e : v i = -v (i/3) := by rw [three i b,ite_eq_right (by omega)]
      simp [sample,off,h4,h9,sign,orient,addr,factor,a,b,e]
    · simp [sample,off,h4,h9,sign,orient,addr,factor,a,b]

theorem universal_fails :
    ∃ x y : ℕ → ℝ, bounded x ∧ bounded y ∧ signalR x ≠ signalR y ∧
     ∀ k : G, 6 < Nat.gcd k.val size → dft (signalR x) k = dft (signalR y) k := by
  have h0 : allowed (fun _ => 0) := by simp [allowed]
  refine ⟨(fun j => z j),(fun j => ((0 : ℤ) : ℝ)),cast_bounded zAllowed,cast_bounded h0,?_⟩
  rw [cast_signal zAllowed,cast_signal h0]
  have zero : Sixth.signal (fun _ => 0) = 0 := by funext i; simp [Sixth.signal]
  rw [zero]
  constructor
  · obtain ⟨k,_,ne⟩ := sixth_detected
    intro e
    rw [e,map_zero] at ne
    exact ne rfl
  · intro k hk
    rw [visibleZero k hk,map_zero]
    rfl
#print axioms universal_fails
end
end Sweep
