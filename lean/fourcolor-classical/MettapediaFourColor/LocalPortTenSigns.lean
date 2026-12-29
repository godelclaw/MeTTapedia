import MettapediaFourColor.LocalPortMomentShort

/-!
# The boundary left by an unavailable spoke

If position zero cannot be the only representative of its colour, the
other five positions carry all four colours. They repeat one pair.
Read the five ordinary diagonals in cyclic order. Each has two possible
choices for position zero. The endpoints 1 and 5 could also repeat,
giving three further cases.

Use one sign test for each of twelve partitions with four changes
around the rim. The sign of a test is the product of two comparisons,
one within each layer.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Hex
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false

def tag (w : Word 6) : Fin 13 :=
  if w 1 = w 5 then (if w 0 = w 2 then 10 else if w 0 = w 3 then 11 else 12)
  else if w 1 = w 3 then (if w 0 = w 2 then 0 else 1)
  else if w 2 = w 4 then (if w 0 = w 2 then 2 else 3)
  else if w 3 = w 5 then (if w 0 = w 2 then 4 else 5)
  else if w 4 = w 1 then (if w 0 = w 2 then 6 else 7)
  else if w 0 = w 3 then 8 else 9

def cuts : Fin 12 → Probe 6 := ![
  ⟨![true,false,true,false,false,true], 1,2,3,5, 1⟩,
  ⟨![true,true,true,false,true,false], 0,3,4,5, 2⟩,
  ⟨![true,false,true,true,true,false], 0,1,2,5, 0⟩,
  ⟨![true,false,true,false,true,true], 1,2,3,4, 1⟩,
  ⟨![true,false,true,true,false,false], 0,1,2,4, 0⟩,
  ⟨![true,false,true,true,false,true], 1,2,4,5, 1⟩,
  ⟨![true,true,false,true,true,false], 0,2,3,5, 1⟩,
  ⟨![true,false,false,true,false,true], 1,3,4,5, 2⟩,
  ⟨![true,true,false,true,false,false], 0,2,3,4, 1⟩,
  ⟨![true,true,false,true,false,true], 2,3,4,5, 2⟩,
  ⟨![true,false,false,true,true,false], 0,1,3,5, 0⟩,
  ⟨![true,true,false,false,true,false], 0,2,4,5, 1⟩]

theorem cuts_valid : ∀ i, (cuts i).Valid := by decide +kernel

def rows (v : Fin 13 → ℤ) : Fin 12 → ℤ := ![
  v 6 - v 0,
  v 6 - v 2,
  v 3 - v 2,
  v 9 - v 2,
  v 6 + v 11 - v 10 - v 7,
  v 4 - v 8,
  v 1 - v 7,
  v 3 - v 7,
  v 3 - v 8,
  v 11,
  v 11 + v 9 - v 8 - v 12,
  v 9 - v 5]

def ticket (w : Word 6) (i : Fin 13) : ℤ := if tag w = i then 1 else 0

private theorem normalized :
    ∀ x y z u : Ink, let w : Word 6 := ![0,(0,1),x,y,z,u]
    Proper w → Full w → uniqueAt w 0 = 0 →
    ∀ i, pay (cuts i) w = rows (ticket w) i := by
  decide +kernel

theorem signs {w : Word 6} (h : Proper w) (all : Full w)
    (miss : uniqueAt w 0 = 0) (i : Fin 12) :
    pay (cuts i) w = rows (ticket w) i := by
  let t := fix (w 0) (w 1) ∘ w
  obtain ⟨ok,cov,x,y,e⟩ := fixed_word w h all
  have eq : ![0,(0,1),t 2,t 3,t 4,t 5] = t := by
    funext j
    fin_cases j
    exacts [x.symm,y.symm,rfl,rfl,rfl,rfl]
  have keep : tag t = tag w := by
    simp only [tag,t,Function.comp_apply,(fix_inj _ _).eq_iff]
  have law := normalized (t 2) (t 3) (t 4) (t 5)
  dsimp only at law
  rw [eq] at law
  have tk : ticket t = ticket w := by funext j; rw [ticket,ticket,keep]
  have r := law ok cov ((e _).trans miss) i
  rw [tk] at r
  simpa only [t, fixed_pay] using r

end
end FourColor.Augment.Local.Port.Dual.Moment.Hex
