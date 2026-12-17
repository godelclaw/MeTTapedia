import MettapediaFourColor.LocalPolarTile

/-! Two sign periods and their common phase -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def cap (b : Bool) : Cap
  | none => (some 0,b)
  | some t => if t = 0 then (some 0,b) else (some 1,!b)

def word (l₀ l₁ l₂ r₀ r₁ r₂ : Bool) (x : Slot) : Bool :=
  if x.1 then (if x.2 = 0 then r₀ else if x.2 = 1 then r₁ else r₂)
  else (if x.2 = 0 then l₀ else if x.2 = 1 then l₁ else l₂)

def fast (r : Fin 4) (x : Slot) : Bool :=
  match r with
  | 0 => word true true false false false true x
  | 1 => word true false true false true false x
  | 2 => word true true true true false false x
  | 3 => word false true true false false false x

def slow (r : T) (x : Slot) : Bool :=
  match r with
  | 0 => fast 0 x
  | 1 => fast 1 x
  | 2 => word false true true true false false x

def fixedTile (r : Fin 4) : Tile := fun x => (some (if x.2 = 0 then 1 else 0),fast r x)

def looseTile (r : T) (u v : Bool) : Tile := fun x =>
  (if x.2 = 0 ∧ (if x.1 then v else u) then none else some 0, slow r x)

theorem fast_edges : (∀ r, Cross (fixedTile r)) ∧ ∀ r, Join (fixedTile r) (fixedTile (r+1)) := by
  decide +kernel

theorem slow_edges : (∀ r u v, Cross (looseTile r u v)) ∧
    ∀ r u v, Join (looseTile r u false) (looseTile (r+1) false v) := by
  decide +kernel

theorem handoff : Join (fixedTile 3) (looseTile 0 true false) := by decide +kernel

def f4 (i : ℕ) : Fin 4 := ⟨i%4,by omega⟩
def f3 (i : ℕ) : T := ⟨i%3,by omega⟩

theorem f4_next (i : ℕ) : f4 (i+1) = f4 i + 1 := by
  simp [f4,Fin.ext_iff,Fin.val_add]

theorem f3_next (i : ℕ) : f3 (i+1) = f3 i + 1 := by
  simp [f3,Fin.ext_iff,Fin.val_add]

def wave (n d i : ℕ) : Tile :=
  if i < d then fixedTile (f4 i)
  else looseTile (f3 i) (decide (i = d)) (decide (i = n))

/-- The gap at the left of the loose portion moves twelve rows at a time.
The terminal version has no loose portion. -/
def march (n d : ℕ) (len : n % 12 = 1) (pos : d ≤ n ∧ d % 12 = 0 ∨ d = n + 1) : Layout n where
  head := cap false
  tail := cap true
  tiles := wave n d
  first := by
    have nonzero : 0 ≠ n := by omega
    by_cases h : d = 0
    · simp only [wave,h,ite_eq_right (lt_irrefl 0),decide_eq_false nonzero]
      decide +kernel
    rw [wave,ite_eq_left (by omega)]
    decide +kernel
  last := by
    have h : f4 n = 1 := by simp [f4,Fin.ext_iff]; omega
    have e : f3 n = 1 := by simp [f3,Fin.ext_iff]; omega
    rcases pos with a|a
    · have l : n ≠ d := by omega
      simp only [wave,ite_eq_right (not_lt.mpr a.1),decide_eq_false l,e]
      decide +kernel
    rw [wave,ite_eq_left (by omega),h]
    decide +kernel
  cross := by
    intro i _
    unfold wave
    split
    · exact fast_edges.1 _
    exact slow_edges.1 _ _ _
  join := by
    intro i y
    by_cases z : i+1 < d
    · rw [wave,wave,ite_eq_left (by omega),ite_eq_left z,f4_next]
      exact fast_edges.2 _
    by_cases w : i < d
    · have b : i+1 = d := by omega
      have g : f4 i = 3 := by simp [f4,Fin.ext_iff]; omega
      have l : f3 d = 0 := by simp [f3,Fin.ext_iff]; omega
      have u : d ≠ n := by omega
      simpa [wave,w,b,g,l,u] using handoff
    have e : i+1 ≠ d := by omega
    have j : i ≠ n := by omega
    simp only [wave,ite_eq_right w,ite_eq_right z,f3_next,decide_eq_false j,decide_eq_false e]
    exact slow_edges.2 _ _ _

end
end FourColor.Augment.Local.Polar
