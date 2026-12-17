import Std

namespace PartialObservation
variable {X Y : Type}

/-- A query may be determined without identifying its source. -/
def Forced (fits : X → Prop) (q : X → Y) (v : Y) :=
  (∃ x, fits x) ∧ ∀ x, fits x → q x = v

theorem enumerate (fits : X → Prop) (q : X → Y) (v : Y)
    (xs : List X) (complete : ∀ x, x ∈ xs ↔ fits x) :
    Forced fits q v ↔ xs ≠ [] ∧ ∀ x ∈ xs, q x = v := by
  constructor
  · rintro ⟨⟨x,hx⟩,h⟩
    exact ⟨fun e => by have hm := (complete x).mpr hx; simp [e] at hm,
      fun y hy => h y ((complete y).mp hy)⟩
  · rintro ⟨ne,h⟩
    refine ⟨?_,fun y hy => h y ((complete y).mpr hy)⟩
    cases xs with
    | nil => exact False.elim (ne rfl)
    | cons a l => exact ⟨a,(complete a).mp List.mem_cons_self⟩

theorem conflict {fits : X → Prop} {q : X → Y} {x y : X}
    (a : fits x) (b : fits y) (d : q x ≠ q y) :
    ∀ v, ¬ Forced fits q v :=
  fun _ h => d ((h.2 x a).trans (h.2 y b).symm)

#print axioms enumerate
#print axioms conflict
end PartialObservation
