import Std
namespace Sixth
set_option maxRecDepth 8000
set_option maxHeartbeats 6000000

def N := 720720
def reference := include_str "reference.txt"
def recovered := include_str "refined6.txt"
theorem exact_data : recovered = reference := rfl
theorem exact_readout {A : Type} (read : String → Fin N → A) (k : Fin N) :
    read recovered k = read reference k := by rw [exact_data]

def digit (a n : Nat) : Int := Int.ofNat ((a >>> (2*n)) % 4) - 1
def h (n : Nat) := digit 0x5555555555595555595559455559555555855555514555515551954551555555955545595555595559a55559555555655555516545515551556551555555155545595555595559055559555555055555514545515551154551555555555555595555595559655559555555a5555551655551555195655155555595556559555559555985555955555545555551456551555155455155555515556559555559555925555955555525555551656551555115655155 (n%720)
def u (n : Nat) := digit 0x229 (n%7)
def v (n : Nat) := digit 0x80a89 (n%11)
def w (n : Nat) := digit 0x2280289 (n%13)
def z (n : Nat) := h n * u n * v n * w n

def tests (i : Nat) : Prop :=
  (-1 ≤ h i ∧ h i ≤ 1) ∧
  h (2*i) = (if i%2 = 0 then 0 else -h i) ∧
  h (3*i) = (if i%3 = 0 then 0 else h i)
instance (i : Nat) : Decidable (tests i) := by unfold tests; infer_instance
theorem testH : ∀ i : Fin 720, tests i.val := by decide +kernel
#print axioms testH

theorem hLaws (n : Nat) : tests n := by
  have h0 := testH ⟨n%720, Nat.mod_lt _ (by decide)⟩
  unfold tests h at *
  simp only [Nat.mod_mod, Nat.mul_mod_mod, show n%720%2=n%2 by omega,
    show n%720%3=n%3 by omega] at h0
  exact h0


theorem uLaws (n : Nat) : (-1 ≤ u n ∧ u n ≤ 1) ∧
    u (2*n) = u n ∧ u (3*n) = -u n := by
  have aux : ∀ i : Fin 7, (-1 ≤ u i.val ∧ u i.val ≤ 1) ∧
      u (2*i.val) = u i.val ∧ u (3*i.val) = -u i.val := by decide +kernel
  have h0 := aux ⟨n%7, Nat.mod_lt _ (by decide)⟩
  unfold u at *
  simp only [Nat.mod_mod, Nat.mul_mod_mod] at h0
  exact h0

theorem vLaws (n : Nat) : (-1 ≤ v n ∧ v n ≤ 1) ∧
    v (2*n) = -v n ∧ v (3*n) = v n := by
  have aux : ∀ i : Fin 11, (-1 ≤ v i.val ∧ v i.val ≤ 1) ∧
      v (2*i.val) = -v i.val ∧ v (3*i.val) = v i.val := by decide +kernel
  have h0 := aux ⟨n%11, Nat.mod_lt _ (by decide)⟩
  unfold v at *
  simp only [Nat.mod_mod, Nat.mul_mod_mod] at h0
  exact h0

theorem wLaws (n : Nat) : (-1 ≤ w n ∧ w n ≤ 1) ∧
    w (2*n) = -w n ∧ w (3*n) = w n := by
  have aux : ∀ i : Fin 13, (-1 ≤ w i.val ∧ w i.val ≤ 1) ∧
      w (2*i.val) = -w i.val ∧ w (3*i.val) = w i.val := by decide +kernel
  have h0 := aux ⟨n%13, Nat.mod_lt _ (by decide)⟩
  unfold w at *
  simp only [Nat.mod_mod, Nat.mul_mod_mod] at h0
  exact h0

theorem smallMul {a b : Int} (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    -1 ≤ a*b ∧ a*b ≤ 1 := by
  have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  rcases this with rfl|rfl|rfl <;> simp <;> omega

def allowed (x : Nat → Int) : Prop := ∀ n, (-1 ≤ x n ∧ x n ≤ 1) ∧
  x (2*n) = (if n%2 = 0 then 0 else -x n) ∧
  x (3*n) = (if n%3 = 0 then 0 else -x n)
theorem zAllowed : allowed z := by
  intro n
  obtain ⟨a,b,c⟩ := hLaws n
  obtain ⟨e,f,g⟩ := uLaws n
  obtain ⟨i,j,k⟩ := vLaws n
  obtain ⟨l,m,o⟩ := wLaws n
  unfold z
  refine ⟨smallMul (smallMul (smallMul a e) i) l, ?_, ?_⟩
  · rw [b,f,j,m]; split <;> simp [Int.neg_mul, Int.mul_neg, Int.zero_mul]
  · rw [c,g,k,o]; split <;> simp [Int.neg_mul, Int.mul_neg, Int.zero_mul]

def fold (s : Nat) (x : Nat → Int) (n : Nat) : Nat → Int
| 0 => 0
| j+1 => fold s x n j + x (n+s*j)

theorem foldScale (s : Nat) (x y : Nat → Int) (n : Nat)
    (hy : ∀ j, y (n+s*j) = y n) (d : Nat) :
    fold s (fun i => x i * y i) n d = fold s x n d * y n := by
  induction d with
  | zero => simp [fold]
  | succ j ih => rw [fold, fold, ih, hy, Int.add_mul]

theorem vanish7 (n : Nat) : fold 102960 z n 7 = 0 := by
  have aux : ∀ t : Fin 7, fold 102960 u t.val 7 = 0 := by decide +kernel
  have hh := aux ⟨n%7, Nat.mod_lt _ (by decide)⟩
  change fold 102960 u (n%7) 7 = 0 at hh
  have loc : fold 102960 u n 7 = 0 := by
    simp only [fold, u, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => h i * v i * w i
  have eq : z = fun i => u i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+102960*j) = y n := by
    intro j
    unfold y h v w
    simp only [show (n+102960*j)%720 = n%720 by omega, show (n+102960*j)%11 = n%11 by omega, show (n+102960*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish8 (n : Nat) : fold 90090 z n 8 = 0 := by
  have aux : ∀ t : Fin 720, fold 90090 h t.val 8 = 0 := by decide +kernel
  have hh := aux ⟨n%720, Nat.mod_lt _ (by decide)⟩
  change fold 90090 h (n%720) 8 = 0 at hh
  have loc : fold 90090 h n 8 = 0 := by
    simp only [fold, h, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => u i * v i * w i
  have eq : z = fun i => h i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+90090*j) = y n := by
    intro j
    unfold y u v w
    simp only [show (n+90090*j)%7 = n%7 by omega, show (n+90090*j)%11 = n%11 by omega, show (n+90090*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish9 (n : Nat) : fold 80080 z n 9 = 0 := by
  have aux : ∀ t : Fin 720, fold 80080 h t.val 9 = 0 := by decide +kernel
  have hh := aux ⟨n%720, Nat.mod_lt _ (by decide)⟩
  change fold 80080 h (n%720) 9 = 0 at hh
  have loc : fold 80080 h n 9 = 0 := by
    simp only [fold, h, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => u i * v i * w i
  have eq : z = fun i => h i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+80080*j) = y n := by
    intro j
    unfold y u v w
    simp only [show (n+80080*j)%7 = n%7 by omega, show (n+80080*j)%11 = n%11 by omega, show (n+80080*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish10 (n : Nat) : fold 72072 z n 10 = 0 := by
  have aux : ∀ t : Fin 720, fold 72072 h t.val 10 = 0 := by decide +kernel
  have hh := aux ⟨n%720, Nat.mod_lt _ (by decide)⟩
  change fold 72072 h (n%720) 10 = 0 at hh
  have loc : fold 72072 h n 10 = 0 := by
    simp only [fold, h, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => u i * v i * w i
  have eq : z = fun i => h i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+72072*j) = y n := by
    intro j
    unfold y u v w
    simp only [show (n+72072*j)%7 = n%7 by omega, show (n+72072*j)%11 = n%11 by omega, show (n+72072*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish11 (n : Nat) : fold 65520 z n 11 = 0 := by
  have aux : ∀ t : Fin 11, fold 65520 v t.val 11 = 0 := by decide +kernel
  have hh := aux ⟨n%11, Nat.mod_lt _ (by decide)⟩
  change fold 65520 v (n%11) 11 = 0 at hh
  have loc : fold 65520 v n 11 = 0 := by
    simp only [fold, v, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => h i * u i * w i
  have eq : z = fun i => v i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+65520*j) = y n := by
    intro j
    unfold y h u w
    simp only [show (n+65520*j)%720 = n%720 by omega, show (n+65520*j)%7 = n%7 by omega, show (n+65520*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish12 (n : Nat) : fold 60060 z n 12 = 0 := by
  have aux : ∀ t : Fin 720, fold 60060 h t.val 12 = 0 := by decide +kernel
  have hh := aux ⟨n%720, Nat.mod_lt _ (by decide)⟩
  change fold 60060 h (n%720) 12 = 0 at hh
  have loc : fold 60060 h n 12 = 0 := by
    simp only [fold, h, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => u i * v i * w i
  have eq : z = fun i => h i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+60060*j) = y n := by
    intro j
    unfold y u v w
    simp only [show (n+60060*j)%7 = n%7 by omega, show (n+60060*j)%11 = n%11 by omega, show (n+60060*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish13 (n : Nat) : fold 55440 z n 13 = 0 := by
  have aux : ∀ t : Fin 13, fold 55440 w t.val 13 = 0 := by decide +kernel
  have hh := aux ⟨n%13, Nat.mod_lt _ (by decide)⟩
  change fold 55440 w (n%13) 13 = 0 at hh
  have loc : fold 55440 w n 13 = 0 := by
    simp only [fold, w, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => h i * u i * v i
  have eq : z = fun i => w i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+55440*j) = y n := by
    intro j
    unfold y h u v
    simp only [show (n+55440*j)%720 = n%720 by omega, show (n+55440*j)%7 = n%7 by omega, show (n+55440*j)%11 = n%11 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]


theorem vanish15 (n : Nat) : fold 48048 z n 15 = 0 := by
  have aux : ∀ t : Fin 720, fold 48048 h t.val 15 = 0 := by decide +kernel
  have hh := aux ⟨n%720, Nat.mod_lt _ (by decide)⟩
  change fold 48048 h (n%720) 15 = 0 at hh
  have loc : fold 48048 h n 15 = 0 := by
    simp only [fold, h, Nat.mod_add_mod] at hh ⊢
    exact hh
  let y := fun i => u i * v i * w i
  have eq : z = fun i => h i * y i := by funext i; unfold z y; ac_rfl
  have per : ∀ j, y (n+48048*j) = y n := by
    intro j
    unfold y u v w
    simp only [show (n+48048*j)%7 = n%7 by omega, show (n+48048*j)%11 = n%11 by omega, show (n+48048*j)%13 = n%13 by omega]
  rw [eq, foldScale _ _ _ _ per, loc, Int.zero_mul]
def sameVisibleFolds (x y : Nat → Int) := ∀ n,
  fold 102960 x n 7 = fold 102960 y n 7 ∧
  fold 90090 x n 8 = fold 90090 y n 8 ∧
  fold 80080 x n 9 = fold 80080 y n 9 ∧
  fold 72072 x n 10 = fold 72072 y n 10 ∧
  fold 65520 x n 11 = fold 65520 y n 11 ∧
  fold 60060 x n 12 = fold 60060 y n 12 ∧
  fold 55440 x n 13 = fold 55440 y n 13 ∧
  fold 48048 x n 15 = fold 48048 y n 15

theorem sixth_collision : ∃ x y, allowed x ∧ allowed y ∧ x 5 ≠ y 5 ∧
    sameVisibleFolds x y ∧ fold 120120 x 5 6 ≠ fold 120120 y 5 6 := by
  refine ⟨z, fun _ => 0, zAllowed, by simp [allowed], by decide, ?_, by decide⟩
  intro n
  exact ⟨vanish7 n, vanish8 n, vanish9 n, vanish10 n, vanish11 n, vanish12 n, vanish13 n, vanish15 n⟩

#print axioms sixth_collision
#print axioms exact_data
#print axioms exact_readout

theorem cop7 (g : Nat) (h : ¬ 7 ∣ g) : g.Coprime 7 := by
  change Nat.gcd g 7 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have chk : ∀ r : Fin 7, r.val ≠ 0 → Nat.gcd r.val 7 = 1 := by decide +kernel
  exact chk ⟨g%7, Nat.mod_lt _ (by decide)⟩ (fun hz => h (Nat.dvd_of_mod_eq_zero hz))


theorem cop11 (g : Nat) (h : ¬ 11 ∣ g) : g.Coprime 11 := by
  change Nat.gcd g 11 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have chk : ∀ r : Fin 11, r.val ≠ 0 → Nat.gcd r.val 11 = 1 := by decide +kernel
  exact chk ⟨g%11, Nat.mod_lt _ (by decide)⟩ (fun hz => h (Nat.dvd_of_mod_eq_zero hz))


theorem cop13 (g : Nat) (h : ¬ 13 ∣ g) : g.Coprime 13 := by
  change Nat.gcd g 13 = 1
  rw [Nat.gcd_comm, Nat.gcd_rec]
  have chk : ∀ r : Fin 13, r.val ≠ 0 → Nat.gcd r.val 13 = 1 := by decide +kernel
  exact chk ⟨g%13, Nat.mod_lt _ (by decide)⟩ (fun hz => h (Nat.dvd_of_mod_eq_zero hz))

def covered (k : Nat) := 7 ∣ k ∨ 8 ∣ k ∨ 9 ∣ k ∨ 10 ∣ k ∨ 11 ∣ k ∨ 12 ∣ k ∨ 13 ∣ k ∨ 15 ∣ k
instance (k : Nat) : Decidable (covered k) := by unfold covered; infer_instance

theorem coverage (k : Nat) (h : 6 < Nat.gcd k 720720) : covered k := by
  let g := Nat.gcd k 720720
  have kg : g ∣ k := Nat.gcd_dvd_left _ _
  have hg : g ∣ 720720 := Nat.gcd_dvd_right _ _
  by_cases a : 7 ∣ g
  · exact Or.inl (Nat.dvd_trans a kg)
  by_cases b : 11 ∣ g
  · unfold covered; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_trans b kg)))))
  by_cases c : 13 ∣ g
  · unfold covered; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_trans c kg)))))))
  have h1 : g ∣ 102960 := (cop7 g a).dvd_of_dvd_mul_right hg
  have h2 : g ∣ 9360 := (cop11 g b).dvd_of_dvd_mul_right h1
  have h3 : g ∣ 720 := (cop13 g c).dvd_of_dvd_mul_right h2
  have chk : ∀ i : Fin 721, 6 < i.val → i.val ∣ 720 → covered i.val := by decide +kernel
  have H : covered g := chk ⟨g, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h3)⟩ h h3
  unfold covered at *
  rcases H with t|t|t|t|t|t|t|t <;> have := Nat.dvd_trans t kg <;> omega

#print axioms coverage

-- A Fourier coefficient at bin k is additive, and unchanged by shifts
-- N/d when d divides k. Work with any such readout in a torsion-free target.
def reps {A : Type} [Zero A] [Add A] (a : A) : Nat → A
| 0 => 0
| j+1 => reps a j + a

theorem blind {A : Type} [Zero A] [Add A]
    (read : (Nat → Int) → A)
    (zero : read (fun _ => 0) = 0)
    (add : ∀ x y, read (fun n => x n + y n) = read x + read y)
    (cancel : ∀ (a : A) (d : Nat), 0 < d → reps a d = 0 → a = 0)
    (k : Nat) (visible : 6 < Nat.gcd k 720720)
    (shift : ∀ d, d ∣ k → d ∣ 720720 → ∀ j,
        read (fun n => z (n + 720720 / d * j)) = read z) :
    read z = read (fun _ => 0) := by
  rw [zero]
  have step (d : Nat) (pos : 0 < d) (hd : d ∣ k) (hn : d ∣ 720720)
      (hz : ∀ n, fold (720720/d) z n d = 0) : read z = 0 := by
    have loop (j : Nat) : read (fun n => fold (720720/d) z n j) = reps (read z) j := by
      induction j with
      | zero => exact zero
      | succ j ih =>
        change read (fun n => fold (720720/d) z n j + z (n + 720720/d*j)) = reps (read z) j + read z
        rw [add, ih, shift d hd hn j]
    apply cancel (read z) d pos
    rw [← loop d, show (fun n => fold (720720/d) z n d) = (fun _ => 0) from funext hz, zero]
  rcases coverage k visible with t|t|t|t|t|t|t|t
  · exact step 7 (by decide) t (by decide) vanish7
  · exact step 8 (by decide) t (by decide) vanish8
  · exact step 9 (by decide) t (by decide) vanish9
  · exact step 10 (by decide) t (by decide) vanish10
  · exact step 11 (by decide) t (by decide) vanish11
  · exact step 12 (by decide) t (by decide) vanish12
  · exact step 13 (by decide) t (by decide) vanish13
  · exact step 15 (by decide) t (by decide) vanish15

#print axioms blind
end Sixth
