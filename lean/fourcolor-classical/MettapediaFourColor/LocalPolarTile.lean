import MettapediaFourColor.LocalPolarSphere

/-! Checking a strip by its complete port assignments -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

abbrev Stamp := Option T × Bool
abbrev Cap := Option T → Stamp
abbrev Tile := Slot → Stamp

def OK (a : Stamp) (j : T) (b : Stamp) (k : T) : Prop :=
  (a.1 = some j ↔ b.1 = some k) ∧ (a.1 ≠ some j → a.2 ≠ b.2)

instance (a : Stamp) (j : T) (b : Stamp) (k : T) : Decidable (OK a j b k) := by
  unfold OK
  infer_instance

theorem OK.rev {a b : Stamp} {j k : T} (h : OK a j b k) : OK b k a j :=
  ⟨h.1.symm,fun e => (h.2 (mt h.1.mp e)).symm⟩

def Cross (v : Tile) := ∀ j, OK (v (false,j)) 1 (v (true,j)) 1
def Join (u v : Tile) := ∀ j, OK (u (true,j)) 0 (v (false,j)) 0 ∧
  OK (u (false,j+1)) 2 (v (true,j)) 2
def EndCap (b : Bool) (c : Cap) (v : Tile) := ∀ j,
  OK (c none) j (c (some j)) 0 ∧
  OK (c (some j)) 1 (v (b,j)) 0 ∧
  OK (c (some (if b then j-1 else j+1))) 2 (v (!b,j)) 2

instance (v : Tile) : Decidable (Cross v) := by unfold Cross; infer_instance
instance (u v : Tile) : Decidable (Join u v) := by unfold Join; infer_instance
instance (b : Bool) (c : Cap) (v : Tile) : Decidable (EndCap b c v) := by
  unfold EndCap
  infer_instance

structure Layout (n : ℕ) where
  head : Cap
  tail : Cap
  tiles : ℕ → Tile
  first : EndCap false head (tiles 0)
  last : EndCap true tail (tiles n)
  cross : ∀ i ≤ n, Cross (tiles i)
  join : ∀ i < n, Join (tiles i) (tiles (i+1))

namespace Layout
variable (d : Layout n)

def atSite : V n → Stamp
  | .inl (false,x) => d.head x
  | .inl (true,x) => d.tail x
  | .inr (i,x) => d.tiles i x

theorem read_row {i : ℕ} (a : i ≤ n) (b : Bool) (j : T) :
    d.atSite (pin n i b j) = d.tiles i (b,j) := by simp [atSite,pin,min_eq_left a]

theorem back_links (i : Fin (n + 1)) (t : T) :
    OK (d.tiles i (false,t)) 0 (d.atSite (left n i true t)) (if i.val = 0 then 1 else 0) ∧
    OK (d.tiles i (true,t)) 2 (d.atSite (left n i false (t+1))) 2 := by
  by_cases a : i.val = 0
  · rw [a,left,left,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨(d.first t).2.1.rev,(d.first t).2.2.rev⟩
  rw [left,left,ite_eq_right a,ite_eq_right a,ite_eq_right a,
    d.read_row (by omega),d.read_row (by omega)]
  have e := d.join (i.val-1) (by omega) t
  rw [Nat.sub_add_cancel (by omega)] at e
  exact ⟨e.1.rev,e.2.rev⟩

theorem forward_links (i : Fin (n + 1)) (t : T) :
    OK (d.tiles i (true,t)) 0 (d.atSite (right n i false t)) (if i.val = n then 1 else 0) ∧
    OK (d.tiles i (false,t)) 2 (d.atSite (right n i true (t-1))) 2 := by
  by_cases a : i.val = n
  · rw [a,right,right,ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨(d.last t).2.1.rev,(d.last t).2.2.rev⟩
  rw [right,right,ite_eq_right a,ite_eq_right a,ite_eq_right a,
    d.read_row (by omega),d.read_row (by omega)]
  have e := (d.join i (by omega) (t-1)).2
  rw [sub_add_cancel] at e
  exact ⟨(d.join i (by omega) t).1,e⟩

theorem valid (v : V n) (j : T) :
    OK (d.atSite v) j (d.atSite (port v j)) (back v j) := by
  rcases v with ⟨b,_|t⟩|⟨i,b,t⟩
  · cases b
    · exact (d.first j).1
    exact (d.last j).1
  · cases b <;> fin_cases j
    · exact (d.first t).1.rev
    · exact (d.first t).2.1
    · have h := (d.first (t-1)).2.2
      simp only [Bool.false_eq_true,ite_false,sub_add_cancel] at h
      exact h
    · exact (d.last t).1.rev
    · simpa [port,back,atSite,pin] using (d.last t).2.1
    have h := (d.last (t+1)).2.2
    simp only [ite_true,add_sub_cancel_right] at h
    simpa [port,back,atSite,pin] using h
  have e := d.cross i (by omega) t
  cases b <;> fin_cases j
  · simpa [port,back,atSite] using (d.back_links i t).1
  · simpa [port,back,atSite] using e
  · simpa [port,back,atSite] using (d.forward_links i t).2
  · simpa [port,back,atSite] using (d.forward_links i t).1
  · simpa [port,back,atSite] using e.rev
  simpa [port,back,atSite] using (d.back_links i t).2

def tag (v : V n) := (d.atSite v).1
def shade (v : V n) : F2 := if (d.atSite v).2 then 1 else 0

theorem accepts : Accept d.tag d.shade := by
  intro v j
  have h := d.valid v j
  refine ⟨h.1,fun e => ?_⟩
  have u := h.2 e
  unfold shade
  cases a : (d.atSite v).2 <;> cases b : (d.atSite (port v j)).2 <;> simp_all

def play : Actual (graph n) := now d.accepts.legal

end Layout

end
end FourColor.Augment.Local.Polar
