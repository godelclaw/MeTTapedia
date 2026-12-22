import MettapediaFourColor.LocalLadderIndex

/-! # Crossbars, rails and rungs

The ends are ladders. Each rail alternates between a vertex receiving
a meridian and one carrying a crossbar. Each tip receives two meridians. -/
namespace FourColor.Augment.Local.Ladder
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
attribute [local instance] Classical.propDecidable
variable {k : ℕ}

abbrev V (k : ℕ) := (Row k × I k) ⊕ (Bool × Bool × X k) ⊕ (Bool × Bool × Y k)
def bar (t : Row k) (j : I k) : V k := .inl (t,j)
def post (b q : Bool) (x : X k) : V k := .inr (.inl (b,q,x))
def tie (b q : Bool) (y : Y k) : V k := .inr (.inr (b,q,y))

def mid (x : X k) : J k := ⟨x.val+1,by omega⟩
def first (k : ℕ) : J k := ⟨0,by have := wide k; omega⟩
def last (k : ℕ) : J k := ⟨m k-1,by have := wide k; omega⟩
def socket (i : J k) : X k := ⟨min (i.val-1) (m k-3), by have := wide k; omega⟩
def slot (i : J k) : T := if i.val = 0 then 0 else if i.val+1 = m k then 2 else 1
def lo (y : Y k) : X k := ⟨y.val,by omega⟩
def hi (y : Y k) : X k := ⟨y.val+1,by omega⟩
def cap (b : Bool) (j : I k) : V k :=
  post b (splitAt (localAt b j)) (socket (foldAt (localAt b j)))
def foot (b q : Bool) (i : J k) : V k := bar (endAt k b) (col b q i)
def up (t : Row k) (j : I k) : V k :=
  if e : t.val = 0 then cap false j else bar ⟨t.val-1,by omega⟩ j
def down (t : Row k) (j : I k) : V k :=
  if e : t.val = h k then cap true j else bar ⟨t.val+1,by omega⟩ j

def port : V k → T → V k
  | .inl (t,j), i => if i = 0 then up t j else if i = 1 then bar t (mate t j) else down t j
  | .inr (.inl (b,q,x)), i =>
    if i = 0 then
      if e : x.val = 0 then foot b q (first k) else tie b q ⟨x.val-1,by omega⟩
    else if i = 1 then foot b q (mid x)
    else if e : x.val + 3 = m k then foot b q (last k) else tie b q ⟨x.val,by omega⟩
  | .inr (.inr (b,q,y)), i =>
    if i = 0 then post b q (lo y) else if i = 1 then tie b (!q) y else post b q (hi y)

def endSlot (b : Bool) : T := if b then 2 else 0

def back : V k → T → T
  | .inl (t,j), i =>
    if i = 0 then if t.val = 0 then slot (foldAt (localAt false j)) else 2
    else if i = 1 then 1
    else if t.val = h k then slot (foldAt (localAt true j)) else 0
  | .inr (.inl (b,_,x)), i =>
    if i = 0 then if x.val = 0 then endSlot b else 2
    else if i = 1 then endSlot b
    else if x.val + 3 = m k then endSlot b else 0
  | .inr (.inr _), i => if i = 0 then 2 else if i = 1 then 1 else 0

@[simp] theorem socket_mid (x : X k) : socket (mid x) = x := by
  apply Fin.ext
  simp only [socket,mid]
  omega

@[simp] theorem cap_col (b q : Bool) (i : J k) :
    cap b (col b q i) = post b q (socket i) := by simp [cap]

@[simp] theorem tip (b : Bool) (j : I k) :
    port (bar (endAt k b) j) (endSlot b) = cap b j := by
  cases b <;> simp [bar,endAt,endSlot,port,up,down]

theorem attach (b q : Bool) (i : J k) :
    port (post b q (socket i)) (slot i) = foot b q i := by
  have := wide k
  by_cases z : i.val = 0
  · have u : i = first k := Fin.ext z
    subst i
    simp [slot,first,socket,post,port]
  by_cases v : i.val+1 = m k
  · have r : min (i.val-1) (m k-3) + 3 = m k := by omega
    have u : last k = i := Fin.ext (by simp only [last]; omega)
    simp [slot,z,v,socket,post,port,r,u,-Fin.val_eq_zero_iff]
  have t : mid (socket i) = i := Fin.ext (by simp only [mid,socket]; omega)
  simp only [slot,ite_eq_right z,ite_eq_right v]
  change foot b q (mid (socket i)) = _
  rw [t]

theorem tie_left (b q : Bool) (y : Y k) :
    port (post b q (lo y)) 2 = tie b q y := by
  simp [post,port,lo,show y.val+3 ≠ m k by omega]

theorem tie_right (b q : Bool) (y : Y k) :
    port (post b q (hi y)) 0 = tie b q y := by
  simp [post,port,hi]

theorem at_cap (b : Bool) (j : I k) :
    port (cap b j) (slot (foldAt (localAt b j))) = bar (endAt k b) j := by
  unfold cap
  rw [attach]
  simp [foot,col]

theorem port_up {t u : Row k} (a : t.val + 1 = u.val) (j : I k) :
    port (bar u j) 0 = bar t j := by
  simp [bar,port,up,show u.val ≠ 0 by omega,Fin.ext_iff,-Fin.val_eq_zero_iff]
  omega

theorem port_down {t u : Row k} (a : t.val + 1 = u.val) (j : I k) :
    port (bar t j) 2 = bar u j := by
  simp [bar,port,down,show t.val ≠ h k by omega,Fin.ext_iff,-Fin.val_eq_zero_iff,a]

end
end FourColor.Augment.Local.Ladder
