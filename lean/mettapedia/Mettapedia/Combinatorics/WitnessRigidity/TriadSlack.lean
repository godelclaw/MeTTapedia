import Mettapedia.Combinatorics.WitnessRigidity.TriadSelect

/-!
# Removing the two outputs on the correcting line
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace Triad

open Lift

variable {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
  {q : X → Y} (E : X)

def slack (q : X → Y) (E : X) := Submodule.span F {q E,q (-E)}

def view (h : Quadratic q) (e : q 0 = 0) : Reader q E (Y ⧸ slack q E) where
  quad := h
  zero := e
  out := (slack q E).mkQ
  erase t := by
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    rcases (show ∀ x : F, x = 0 ∨ x = 1 ∨ x = -1 by decide) t with rfl|rfl|rfl
    · simp [e]
    all_goals apply Submodule.subset_span; simp

def four (q : X → Y) (E x y : X) : Bool × Bool → Y
  | (false,false) => q E
  | (false,true) => q (-E)
  | (true,false) => polar q E x
  | (true,true) => polar q E y

def sub (q : X → Y) (E x y : X) := Submodule.span F (Set.range (four q E x y))

omit [Module F X] in
theorem sub_small (x y : X) : finrank F (sub q E x y) ≤ 4 := by
  have b := finrank_range_le_card (R := F) (four q E x y)
  rw [show (4 : ℕ) = Fintype.card (Bool × Bool) by decide]
  exact b

omit [Module F X] in
theorem slack_le (x y : X) : slack q E ≤ sub q E x y := by
  apply Submodule.span_mono
  intro u p
  rcases p with rfl|p
  · exact ⟨(false,false),rfl⟩
  rw [Set.mem_singleton_iff.mp p]
  exact ⟨(false,true),rfl⟩

theorem sub_contains (h : Quadratic q) (e : q 0 = 0) {x y u : X}
    (p : ∃ a b : F, (view E h e).axis u =
      a • (view E h e).axis x + b • (view E h e).axis y) :
    polar q E u ∈ sub q E x y := by
  obtain ⟨a,b,t⟩ := p
  have r : (slack q E).mkQ (polar q E u) =
      (slack q E).mkQ (a • polar q E x + b • polar q E y) := by
    rw [map_add,map_smul,map_smul]
    exact t
  have k := slack_le (q := q) E x y ((Submodule.Quotient.eq _).mp r)
  have r₁ : polar q E x ∈ sub q E x y := Submodule.subset_span
    (show _ ∈ Set.range (four q E x y) from ⟨(true,false),rfl⟩)
  have r₂ : polar q E y ∈ sub q E x y := Submodule.subset_span
    (show _ ∈ Set.range (four q E x y) from ⟨(true,true),rfl⟩)
  simpa using (sub q E x y).add_mem k ((sub q E x y).add_mem
    ((sub q E x y).smul_mem a r₁) ((sub q E x y).smul_mem b r₂))

end Triad
end Mettapedia.Combinatorics.WitnessRigidity
