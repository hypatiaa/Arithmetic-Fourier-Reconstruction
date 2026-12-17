import Nine
import Enclosure

namespace Sweep
open Sixth ZMod
noncomputable section

def rawSignal (i : G) : ℂ := (target i.val : ℝ)

-- Check also the samples away from the core, including index zero.
def encoded (i : ℕ) : ℤ :=
  if off i then 0 else if orient i true then target (addr i) else -target (addr i)

def recordMatches : Bool := recording.size == size &&
  (List.range size).all fun i => target i == encoded i

theorem file_check : recordMatches = true := by native_decide

theorem file_signal : signalR referenceR = rawSignal := by
  funext i
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp file_check).2 i.val
    (List.mem_range.mpr i.val_lt)
  have e : target i.val = encoded i.val := eq_of_beq h
  unfold rawSignal
  rw [e]
  unfold signalR referenceR sample sign encoded
  split_ifs <;> simp

theorem admissible : bounded referenceR := by
  intro j _ _
  unfold referenceR target
  dsimp only
  split_ifs <;> norm_num

theorem nine_sweep_uniqueness {x : ℕ → ℝ} (h : bounded x)
    (visible : ∀ k : G, 6 < Nat.gcd k.val size → dft (signalR x) k = dft rawSignal k) :
    signalR x = rawSignal := by
  rw [← file_signal] at visible ⊢
  exact unique_of_closed h visible 9 nine

theorem singleton :
    {f : G → ℂ | (∃ x, bounded x ∧ f = signalR x) ∧
      ∀ k : G, 6 < Nat.gcd k.val size → dft f k = dft rawSignal k} = {rawSignal} := by
  ext f
  constructor
  · rintro ⟨⟨x,h,rfl⟩,hv⟩
    exact nine_sweep_uniqueness h hv
  · intro h
    change f = rawSignal at h
    subst f
    exact ⟨⟨referenceR,admissible,file_signal.symm⟩,fun _ _ => rfl⟩
#print axioms file_signal
#print axioms nine_sweep_uniqueness
#print axioms singleton
end
end Sweep
