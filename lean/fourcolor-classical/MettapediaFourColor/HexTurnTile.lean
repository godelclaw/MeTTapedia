import Mettapedia.GraphTheory.FourColor.ColorAlgebra

/-!
# The two opposite comparisons that fill a triangle
-/
namespace FourColor.HexTurn
open Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

/-- a,b,c each touch one missing vertex. i,j,k each touch two
and are opposite a,b,c respectively. Read the rim a k b i c j. -/
def Turn (a b c i j k : F2) :=
  (a ≠ b ∧ i = j) ∨ (b ≠ c ∧ j = k) ∨ (c ≠ a ∧ k = i)

def Fits (x : Color) (a i j : Color) :=
  x ≠ a ∧ x ≠ i ∧ x ≠ j

def Full (a b c i j k : Color) :=
  ∃ x y z : Color, x ≠ y ∧ y ≠ z ∧ z ≠ x ∧
    Fits x a j k ∧ Fits y b k i ∧ Fits z c i j

variable {l r a b c i j k : F2} {x y z : Color}

theorem Full.step {a b c i j k : Color} (p : Full a b c i j k) : Full b c a j k i := by
  obtain ⟨x,y,z,xy,yz,zx,u,v,w⟩ := p
  exact ⟨y,z,x,yz,zx,xy,v,w,u⟩

private theorem mate {u v w : F2} (x : u ≠ v) (y : u ≠ w) : v = w :=
  add_left_cancel (((f2_add_eq_one_iff_ne _ _).mpr x).trans
    ((f2_add_eq_one_iff_ne _ _).mpr y).symm)

private theorem side (d : l ≠ r) (u : F2) : u = l ∨ u = r := by
  by_cases e : u = l
  · exact .inl e
  exact .inr (mate (Ne.symm e) d)

private theorem left (d : l ≠ r) (u : F2) (v w : F2) :
    Fits (l, 1 + u) (l, u) (r, v) (r, w) := by
  simp [Fits, d]

private theorem pair (d : l ≠ r) (ab : a ≠ b) (ij : i = j) (c k : F2) :
    Full (l, a) (l, b) (l, c) (r, i) (r, j) (r, k) := by
  subst j
  refine ⟨(l, 1+a),(l, 1+b),(r, 1+i),?_,?_,?_,left d a _ _,left d b _ _,?_⟩
  · simpa using ab
  · exact fun h => d (congrArg Prod.fst h)
  · exact fun h => d (congrArg Prod.fst h.symm)
  simp [Fits,d.symm]

private theorem lit {u : F2} {z : Color} (h : z.fst = l) (e : z ≠ (l, u)) :
    z.snd ≠ u := fun f => e (Prod.ext h f)

private theorem cross (xy : x ≠ y) (t : x.fst = l) (u : y.fst = l)
    (pa : x ≠ (l, a)) (pb : y ≠ (l, b)) : a ≠ b := by
  rintro rfl
  exact xy (Prod.ext (t.trans u.symm) (mate (lit t pa).symm (lit u pb).symm))

private theorem two (d : l ≠ r) (xy : x ≠ y) (yz : y ≠ z) (zx : z ≠ x)
    (t : Fits x (l, a) (r, j) (r, k)) (u : Fits y (l, b) (r, k) (r, i))
    (v : Fits z (l, c) (r, i) (r, j)) (w : z.fst = r) :
    a ≠ b ∧ i = j := by
  have hx := (side d x.fst).resolve_right (fun g => cross zx w g v.2.2 t.2.1 rfl)
  have hy := (side d y.fst).resolve_right (fun g => cross yz g w u.2.2 v.2.1 rfl)
  exact ⟨cross xy hx hy t.1 u.1, mate (lit w v.2.1) (lit w v.2.2)⟩

/-- The two comparisons are made on the same pair of opposite
short diagonals. Three legal centre colours force one such choice. -/
theorem full_iff (d : l ≠ r) :
    Full (l, a) (l, b) (l, c) (r, i) (r, j) (r, k) ↔ Turn a b c i j k := by
  constructor
  · rintro ⟨x,y,z,xy,yz,zx,t,u,v⟩
    rcases side d x.fst with hx|hx
    · rcases side d y.fst with hy|hy
      · rcases side d z.fst with hz|hz
        · have e : x.snd ≠ y.snd := fun h => xy (Prod.ext (hx.trans hy.symm) h)
          have f : x.snd ≠ z.snd := fun h => zx (Prod.ext (hz.trans hx.symm) h.symm)
          exact False.elim (yz (Prod.ext (hy.trans hz.symm) (mate e f)))
        exact .inl (two d xy yz zx t u v hz)
      exact .inr (.inr (two d zx xy yz v t u hy))
    exact .inr (.inl (two d yz zx xy u v t hx))
  rintro (⟨e,f⟩|⟨e,f⟩|⟨e,f⟩)
  · exact pair d e f c k
  · exact (pair d e f a i).step.step
  exact (pair d e f b j).step

theorem turn_constant (a b c s : F2) :
    Turn a b c s s s ↔ ¬ (a = b ∧ b = c) := by
  simp only [Turn, and_true]
  grind

end
end FourColor.HexTurn
