import MettapediaFourColor.LocalPolarOpening

/-! Two states that spend one extra pair and keep the moves spatially local -/
namespace FourColor.Augment.Local.Polar
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
variable {n : ℕ}

def temporary : Cap
  | none => (some 1,false)
  | some t => if t = 0 then (none,true) else if t = 1 then (some 0,false) else (some 1,true)

def other (b : Bool) : Cap := if b then cap false else fun
  | none => (none,true)
  | some _ => (some 1,false)

def slideSign (b : Bool) (r : T) (x : Slot) : Bool :=
  if b then !slow r x else !x.1

def shortBlock (b : Bool) : Fin 4 → Tile
  | 0 => fun x => (if x.1 then some 0 else
        if x.2 = 0 then some 2 else if x.2 = 1 then none else some 0, slow 2 x)
  | 1 => fun x => (if x = (true,2) then some 2 else some 0,
        if b then slow 0 x else !x.1)
  | 2 => fun x => (if x.2 = 2 then some 1 else some 0,
        if b then word true false false false true false x else !x.1)
  | 3 => fun x => (if x = (false,2) then none else some 0,slideSign b 0 x)

def rest (b : Bool) (r : T) (last : Bool) : Tile := fun x =>
  (if b ∧ last ∧ x = (true,0) then none else some 0, slideSign b r x)

def bridgeTile (n : ℕ) (b : Bool) (i : ℕ) : Tile :=
  if h : i < 4 then shortBlock b ⟨i,h⟩ else rest b (f3 i) (decide (i = n))

theorem short_edges : ∀ b,
    EndCap false temporary (shortBlock b 0) ∧ (∀ r, Cross (shortBlock b r)) ∧
    Join (shortBlock b 0) (shortBlock b 1) ∧ Join (shortBlock b 1) (shortBlock b 2) ∧
    Join (shortBlock b 2) (shortBlock b 3) ∧ Join (shortBlock b 3) (rest b 1 false) := by
  decide +kernel

theorem long_edges : ∀ b, EndCap true (other b) (rest b 1 true) ∧
    (∀ r l, Cross (rest b r l)) ∧
    ∀ r l, Join (rest b r false) (rest b (r+1) l) := by
  decide +kernel

def bridge (a : n % 12 = 1) (g : 12 ≤ n) (b : Bool) : Layout n where
  head := temporary
  tail := other b
  tiles := bridgeTile n b
  first := (short_edges b).1
  last := by
    have e : f3 n = 1 := by simp [f3,Fin.ext_iff]; omega
    simpa [bridgeTile,show ¬ n < 4 by omega,e] using (long_edges b).1
  cross := by
    intro i _
    unfold bridgeTile
    split
    · exact (short_edges b).2.1 _
    exact (long_edges b).2.1 _ _
  join := by
    intro i h
    obtain ⟨_,_,u,v,w,x⟩ := short_edges b
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ 4 ≤ i by omega) with rfl|rfl|rfl|rfl|k
    · exact u
    · exact v
    · exact w
    · change Join (shortBlock b 3) (rest b 1 (decide (4 = n)))
      rwa [decide_eq_false (by omega : 4 ≠ n)]
    rw [bridgeTile,bridgeTile,dite_eq_right (by omega),dite_eq_right (by omega),
      decide_eq_false h.ne,f3_next]
    exact (long_edges b).2.2 _ _

end
end FourColor.Augment.Local.Polar
