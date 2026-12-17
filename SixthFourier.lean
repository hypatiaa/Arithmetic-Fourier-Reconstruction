import Mathlib.Analysis.Fourier.ZMod
import Sixth
noncomputable section
open ZMod
namespace Sixth
set_option Elab.async false
set_option maxHeartbeats 110000
set_option maxRecDepth 4000
abbrev G := ZMod 720720
def signal (x : ℕ → ℤ) (i : G) : ℂ := x i.val
def shiftF (a : G) (f : G → ℂ) := fun i => f (i+a)
theorem shifted (a k : G) (f : G → ℂ) :
    dft (shiftF a f) k = stdAddChar (a*k) * dft f k := by
  rw [dft_apply, dft_apply, Finset.mul_sum]
  simp only [smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun j : G => stdAddChar (a*k) * (stdAddChar (-(j*k)) * f j))]
  apply Finset.sum_congr rfl
  intro i _
  change stdAddChar (-(i*k)) * f (i+a) = stdAddChar (a*k) * (stdAddChar (-((i+a)*k)) * f (i+a))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_mul, neg_add_rev, add_neg_cancel_left]

theorem periodicZ (n : ℕ) : z (n%720720) = z n := by
  unfold z h u v w
  simp only [show n%720720%720=n%720 by omega, show n%720720%7=n%7 by omega,
    show n%720720%11=n%11 by omega, show n%720720%13=n%13 by omega]

theorem shiftedZ (s : ℕ) :
    signal (fun n => z (n+s)) = shiftF s (signal z) := by
  funext i
  unfold shiftF signal
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod, periodicZ]

section Abstract
variable (T : (G → ℂ) ≃ₗ[ℂ] (G → ℂ))
variable (cov : ∀ (a k : G) (f : G → ℂ), T (shiftF a f) k = stdAddChar (a*k) * T f k)
include cov in
theorem vZero (k : G) (hk : 6 < Nat.gcd k.val 720720) :
    T (signal z) k = 0 := by
  let R := fun x => T (signal x) k
  have h0 : R (fun _ => 0) = 0 := by
    have h : signal (fun _ => 0) = 0 := by funext a; simp [signal]
    simp [R,h]
  refine (blind R h0 ?_ ?_ k.val hk ?_).trans h0
  rotate_left 2
  · intro d hd hn j
    dsimp only [R]
    rw [shiftedZ, cov]
    have hv : ((↑(720720 / d * j) : G) * k) = 0 := by
      rw [← ZMod.natCast_zmod_val k, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
      obtain ⟨b,hb⟩ := hd
      rw [hb, show 720720 / d * j * (d*b) = d*(720720/d)*(j*b) by ac_rfl,
          Nat.mul_div_cancel' hn]
      exact dvd_mul_right _ _
    rw [hv, AddChar.map_zero_eq_one, one_mul]
  · intro x y
    have h : signal (fun n => x n + y n) = signal x + signal y := by
      funext n; simp [signal]
    simp [R,h]
  · intro a d hd he
    have r (i : ℕ) : reps a i = (i : ℂ)*a := by
      induction i with
      | zero => simp [reps]
      | succ i ih => simp [reps,ih,add_mul]
    rw [r] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast hd.ne')

def folded (j : ℕ) := signal (fun n => fold 120120 z n j)

lemma folded_succ (j : ℕ) :
    folded (j+1) = folded j + shiftF (↑(120120*j)) (signal z) := by
  rw [← shiftedZ]
  funext i
  simp [folded,signal,fold]

lemma folded_nonzero : folded 6 ≠ 0 := by
  intro h0
  have e := congrFun h0 (5 : G)
  have a : fold 120120 z 5 6 = -6 := by decide
  change ((fold 120120 z ((5 : G).val) 6 : ℤ) : ℂ) = 0 at e
  rw [show (5 : G).val = 5 by decide, a] at e
  norm_num at e

lemma folded_invariant : shiftF 120120 (folded 6) = folded 6 := by

  have step (j : ℕ) :
      shiftF 120120 (folded j) + signal z = folded j + shiftF (↑(120120*j)) (signal z) := by
    induction j with
    | zero =>
      have f0 : folded 0 = 0 := by funext i; simp [folded,signal,fold]
      funext i
      simp [f0,shiftF]
    | succ j ih =>
      have S : shiftF 120120 (shiftF (↑(120120*j)) (signal z)) =
          shiftF (↑(120120*(j+1))) (signal z) := by
        funext t
        simp only [shiftF, add_assoc, Nat.cast_mul, Nat.cast_add, mul_add, mul_one]
        rw [add_comm (120120 : G)]
        norm_num
      have add (x y : G → ℂ) : shiftF 120120 (x+y) = shiftF 120120 x + shiftF 120120 y := rfl
      rw [folded_succ,add,S,add_right_comm,ih]
  have e := step 6
  have h6 : (↑(120120*(6:ℕ)) : G) = 0 := by decide
  have z0 (x : G → ℂ) : shiftF 0 x = x := by funext i; simp [shiftF]
  rw [h6,z0] at e
  exact add_right_cancel e

include cov in
theorem detected : ∃ k : G, Nat.gcd k.val 720720 = 6 ∧ T (signal z) k ≠ 0 := by
  obtain ⟨k,hk⟩ : ∃ k : G, T (folded 6) k ≠ 0 := by
    by_contra! h
    apply folded_nonzero
    apply T.injective
    rw [map_zero]
    exact funext h
  have nz : T (signal z) k ≠ 0 := by
    intro hz
    apply hk
    suffices t : ∀ j, T (folded j) k = 0 from t 6
    intro j
    induction j with
    | zero =>
      have f0 : folded 0 = 0 := by funext i; simp [folded,signal,fold]
      simp [f0]
    | succ j ih => rw [folded_succ,map_add,Pi.add_apply,cov,hz,ih,mul_zero,zero_add]
  have eq := cov 120120 k (folded 6)
  rw [folded_invariant] at eq
  have chars : stdAddChar (120120*k) = 1 :=
    mul_right_cancel₀ hk (eq.symm.trans (one_mul _).symm)
  have prod : 120120*k = 0 := injective_stdAddChar (chars.trans (AddChar.map_zero_eq_one _).symm)
  have hd : 720720 ∣ 120120*k.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    exact_mod_cast prod
  have lo : 6 ∣ Nat.gcd k.val 720720 := Nat.dvd_gcd (by omega) (by decide)
  have hi : ¬ 6 < Nat.gcd k.val 720720 := fun h => nz (vZero T cov k h)
  have hp : 0 < Nat.gcd k.val 720720 := Nat.gcd_pos_of_pos_right _ (by decide)
  exact ⟨k,by omega,nz⟩

end Abstract

theorem visibleZero (k : G) (hk : 6 < Nat.gcd k.val 720720) :
    dft (signal z) k = 0 := vZero dft shifted k hk
theorem sixth_detected : ∃ k : G, Nat.gcd k.val 720720 = 6 ∧ dft (signal z) k ≠ 0 :=
  detected dft shifted
#print axioms sixth_detected
#print axioms visibleZero

def kerAfter (m : ℕ) : Set (G → ℂ) :=
  {f | ∀ k : G, m < Nat.gcd k.val 720720 → dft f k = 0}

theorem strict_kernel : kerAfter 5 ⊂ kerAfter 6 := by
  constructor
  · intro f hf k hk
    exact hf k (by omega)
  · intro hsub
    obtain ⟨k, hg, hn⟩ := sixth_detected
    exact hn (hsub (show signal z ∈ kerAfter 6 from visibleZero) k (by omega))

theorem new_conductor : ∃ k : G, 720720 / Nat.gcd k.val 720720 = 120120 ∧
    dft (signal z) k ≠ 0 := by
  obtain ⟨k,hg,hn⟩ := sixth_detected
  exact ⟨k, by rw [hg], hn⟩

theorem no_universal_decoder
    (decode : (G → ℂ) → ℤ) :
    ∃ x : ℕ → ℤ, allowed x ∧
      decode (fun k : G => if 6 < Nat.gcd k.val 720720 then dft (signal x) k else 0) ≠ x 5 := by
  by_cases h : decode 0 = 0
  · refine ⟨z,zAllowed,?_⟩
    have eq : (fun k : G => if 6 < Nat.gcd k.val 720720 then dft (signal z) k else 0) = 0 := by
      funext k
      split
      · exact visibleZero k (by assumption)
      · rfl
    rw [eq,h]
    decide
  · refine ⟨fun _ => 0, by simp [allowed], ?_⟩
    have eq : signal (fun _ => 0) = 0 := by funext i; simp [signal]
    simp [eq]; exact h

#print axioms strict_kernel
#print axioms new_conductor
#print axioms no_universal_decoder

theorem strict_arithmetic :
    {x : ℕ → ℤ | allowed x ∧ signal x ∈ kerAfter 5} ⊂
    {x : ℕ → ℤ | allowed x ∧ signal x ∈ kerAfter 6} := by
  constructor
  · intro x hx
    exact ⟨hx.1, strict_kernel.1 hx.2⟩
  · intro back
    have hz : signal z ∈ kerAfter 5 := (back (show allowed z ∧ signal z ∈ kerAfter 6
      from ⟨zAllowed, visibleZero⟩)).2
    obtain ⟨k,hg,hn⟩ := sixth_detected
    exact hn (hz k (by omega))

def samples (s : String) (i : G) : ℂ :=
  match s.toList[i.val]? with
  | some '+' => 1
  | some '-' => -1
  | _ => 0

def coeff (s : String) (k : G) := dft (samples s) k / (720720 : ℂ)
def rerun := include_str "fresh6.txt"

theorem rerun_exact : rerun = reference := rfl
theorem amplitude_phase (k : G) :
    coeff recovered k = coeff reference k ∧
    ‖coeff rerun k‖ = ‖coeff reference k‖ ∧
    (coeff reference k ≠ 0 → Complex.arg (coeff rerun k) = Complex.arg (coeff reference k)) := by
  rw [exact_data,rerun_exact]
  exact ⟨rfl,rfl,fun _ => rfl⟩

#print axioms strict_arithmetic
#print axioms amplitude_phase

-- A coordinate update with signed column c and residual r.
def cost {ι : Type} [Fintype ι] (r : ι → ℤ) := ∑ i, r i ^ 2

theorem refinement_decreases {ι : Type} [Fintype ι] (r c : ι → ℤ)
    (accept : cost c < 2 * (∑ i, r i * c i)) :
    cost (fun i => r i - c i) < cost r := by
  have h : cost (fun i => r i - c i) =
      cost r - 2 * (∑ i, r i * c i) + cost c := by
    unfold cost
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [sub_sq,mul_assoc]
  rw [h]
  omega
#print axioms refinement_decreases
end Sixth
