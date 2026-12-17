import Mask
namespace FVLT.Mask
variable {h : ℕ} {f g : ℕ → ℂ}

theorem diff_rules (a : Rules h f) (b : Rules h g) : Rules h (fun n => f n - g n) where
  twice j hj k := by rw [a.twice j hj k,b.twice j hj k]; ring
  thrice j hj k := by rw [a.thrice j hj k,b.thrice j hj k]; ring
  six j hj k := by rw [a.six j hj k,b.six j hj k]
  off j p k u := by rw [a.off j p k u,b.off j p k u,sub_self]

-- It suffices for every erased character to be nontrivial on both subgroups.
theorem mode {z : ℂ} (whole : z^(12*h) = 1)
    (two : z^(6*h) ≠ 1) (three : z^(4*h) ≠ 1) (a : ℂ) :
    Folds h (fun n => a*z^n) := by
  have e2 : (z^(6*h))^2 = 1 := by rw [← pow_mul,show 6*h*2 = 12*h by omega,whole]
  have e3 : (z^(4*h))^3 = 1 := by rw [← pow_mul,show 4*h*3 = 12*h by omega,whole]
  have m2 : z^(6*h)+1 = 0 := by
    apply (mul_eq_zero.mp (show (z^(6*h)-1)*(z^(6*h)+1) = 0 by linear_combination e2)).resolve_left
    exact sub_ne_zero.mpr two
  have m3 : 1+z^(4*h)+(z^(4*h))^2 = 0 := by
    apply (mul_eq_zero.mp (show (z^(4*h)-1)*(1+z^(4*h)+(z^(4*h))^2) = 0 by linear_combination e3)).resolve_left
    exact sub_ne_zero.mpr three
  constructor
  · intro n _ _
    dsimp only
    rw [pow_add]
    linear_combination a*z^n*m2
  · intro n _ _
    dsimp only
    rw [pow_add,pow_add,show 8*h=4*h*2 by omega,pow_mul]
    linear_combination a*z^n*m3

theorem recover (hh : h%6=0) (a : Rules h f) (b : Rules h g)
    (S : Finset ℕ) (z c : ℕ → ℂ)
    (ok : ∀ i ∈ S, z i^(12*h)=1 ∧ z i^(6*h)≠1 ∧ z i^(4*h)≠1)
    (masked : ∀ n, 0 < n → n ≤ 12*h → f n - g n = ∑ i ∈ S, c i * z i^n) :
    ∀ n, 0 < n → n ≤ 12*h → f n = g n := by
  have hf : Folds h (fun n => f n - g n) := by
    constructor
    · intro n p k
      dsimp only
      rw [masked n p (by omega),masked _ (by omega) (by omega),← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨u,v,w⟩ := ok i hi
      exact (mode u v w (c i)).1 n p k
    · intro n p k
      dsimp only
      rw [masked n p (by omega),masked _ (by omega) (by omega),masked _ (by omega) (by omega),
        ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨u,v,w⟩ := ok i hi
      exact (mode u v w (c i)).2 n p k
  exact fun n p k => sub_eq_zero.mp (unique_zero hh (diff_rules a b) hf n p k)

theorem wider (a : Rules 60060 f) (b : Rules 60060 g)
    (S : Finset ℕ) (ζ : ℂ) (root : IsPrimitiveRoot ζ 720720) (c : ℕ → ℂ)
    (hidden : ∀ i ∈ S, i % 2 ≠ 0 ∧ i % 3 ≠ 0)
    (masked : ∀ n, 0 < n → n ≤ 720720 → f n - g n = ∑ i ∈ S, c i * (ζ^i)^n) :
    ∀ n, 0 < n → n ≤ 720720 → f n = g n := by
  apply recover (by decide : 60060%6=0) a b S (fun i => ζ^i) c _ masked
  intro i hi
  obtain ⟨h2,h3⟩ := hidden i hi
  change (ζ^i)^720720 = 1 ∧ (ζ^i)^360360 ≠ 1 ∧ (ζ^i)^240240 ≠ 1
  refine ⟨?_,?_,?_⟩
  · rw [← pow_mul, Nat.mul_comm, pow_mul, root.pow_eq_one, one_pow]
  · intro e
    rw [← pow_mul] at e
    obtain ⟨j,hj⟩ := root.dvd_of_pow_eq_one _ e
    omega
  · intro e
    rw [← pow_mul] at e
    obtain ⟨j,hj⟩ := root.dvd_of_pow_eq_one _ e
    omega
#print axioms wider

theorem experiment (a : Rules 60060 f) (b : Rules 60060 g)
    (S : Finset ℕ) (ζ : ℂ) (root : IsPrimitiveRoot ζ 720720) (c : ℕ → ℂ)
    (hidden : ∀ i ∈ S, Nat.Coprime i 720720)
    (masked : ∀ n, 0 < n → n ≤ 720720 → f n - g n = ∑ i ∈ S, c i * (ζ^i)^n) :
    ∀ n, 0 < n → n ≤ 720720 → f n = g n := by
  apply recover (by decide : 60060%6=0) a b S (fun i => ζ^i) c _ masked
  intro i hi
  have r := root.pow_of_coprime i (hidden i hi)
  exact ⟨r.pow_eq_one, fun e => (by decide : ¬720720 ∣ 360360) (r.dvd_of_pow_eq_one _ e),
    fun e => (by decide : ¬720720 ∣ 240240) (r.dvd_of_pow_eq_one _ e)⟩
#print axioms experiment
end FVLT.Mask
