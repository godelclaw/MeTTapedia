import MettapediaFourColor.LocalPortMomentMass

/-!
# Reading a five, five, six triangle in a graph

The two fives are x and y. The six is h. The rim may have other
edges, all of which stay in the exterior. Only the neighbours of
the three interior vertices are prescribed.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {W : Type} {G H : SimpleGraph W} {p : W → Ink} {u v : W}
namespace Triangle

variable {x y h : W} {z : Fin 7 → W} {d : Gap}

def inside (x y h i : W) := i = x ∨ i = y ∨ i = h

structure Frame (G : SimpleGraph W) (x y h : W) (z : Fin 7 → W) : Prop where
  dist : Function.Injective z
  far : ∀ i, ¬inside x y h (z i)
  rim : ∀ i, G.Adj (z i) (z (i+1))
  first : ∀ i, G.Adj x i ↔ i = y ∨ i = h ∨ i = z 0 ∨ i = z 1 ∨ i = z 2
  second : ∀ i, G.Adj y i ↔ i = h ∨ i = x ∨ i = z 2 ∨ i = z 3 ∨ i = z 4
  third : ∀ i, G.Adj h i ↔ i = x ∨ i = y ∨ i = z 4 ∨ i = z 5 ∨ i = z 6 ∨ i = z 0

def hit (x y h : W) (z : Fin 7 → W) (d : Gap) (e : Sym2 W) :=
  (e = s(x,y) ∧ d = .pair) ∨ (e = s(h,z 0) ∧ d = .left) ∨ (e = s(h,z 4) ∧ d = .right)

def realizes (G : SimpleGraph W) (x y h : W) (z : Fin 7 → W) (d : Gap) (p : W → Ink) :=
  ∀ i j, G.Adj i j → (p i = p j ↔ hit x y h z d s(i,j))

namespace Frame

variable (f : Frame G x y h z)
include f

theorem xy : G.Adj x y := (f.first _).mpr (.inl rfl)
theorem xh : G.Adj x h := (f.first _).mpr (.inr (.inl rfl))
theorem yh : G.Adj y h := (f.second _).mpr (.inl rfl)
theorem freeX (i) : z i ≠ x := fun e => f.far i (.inl e)
theorem freeY (i) : z i ≠ y := fun e => f.far i (.inr (.inl e))
theorem freeH (i) : z i ≠ h := fun e => f.far i (.inr (.inr e))

omit f in
theorem off (d : Gap) {i j : W} (a : ¬inside x y h i) (b : ¬inside x y h j) :
    ¬hit x y h z d s(i,j) := by
  simp only [inside,not_or] at a b
  simp [hit,a.1,a.2.1,a.2.2,b.2.2]

omit f in
theorem outside (ok : realizes G x y h z d p) : Vertex.Proper (erase G (inside x y h)) p :=
  fun i j e he => off d e.1 e.2.1 ((ok i j e.2.2).mp he)

theorem read (p : W → Ink) (d : Gap) :
    realizes G x y h z d p ↔
      Vertex.Proper (erase G (inside x y h)) p ∧ Fits (p ∘ z) d (p x) (p y) (p h) := by
  let good (i j : W) := p i = p j ↔ hit x y h z d s(i,j)
  have sym {i j} : good i j → good j i := by
    unfold good
    rw [@eq_comm _ (p j),Sym2.eq_swap]
    exact id
  have check :
      (good x (z 0) ∧ good x (z 1) ∧ good x (z 2) ∧ good y (z 2) ∧ good y (z 3) ∧
       good y (z 4) ∧ good x y ∧ good h x ∧ good h y ∧ good h (z 5) ∧ good h (z 6) ∧
       good h (z 0) ∧ good h (z 4)) ↔ Fits (p ∘ z) d (p x) (p y) (p h) := by
    have zx (i) := (f.freeX i).symm
    have zy (i) := (f.freeY i).symm
    have zh (i) := (f.freeH i).symm
    simp [good,hit,f.freeX,f.freeY,f.freeH,zx,zy,zh,
      f.xy.ne,f.xy.symm.ne,f.xh.ne,f.xh.symm.ne,f.yh.ne,f.yh.symm.ne,f.dist.eq_iff,
      Fits,Hat,Cap,and_assoc,show (5:Fin 7) ≠ 0 by decide,show (6:Fin 7) ≠ 0 by decide,
      show (4:Fin 7) ≠ 0 by decide,show (0:Fin 7) ≠ 4 by decide,
      show (5:Fin 7) ≠ 4 by decide,show (6:Fin 7) ≠ 4 by decide]
  constructor
  · intro r
    refine ⟨outside r,check.mp ?_⟩
    repeat' apply And.intro
    all_goals apply r
    all_goals simp [f.first,f.second,f.third]
  rintro ⟨out,s⟩
  obtain ⟨x0,x1,x2,y2,y3,y4,ab,hx,hy,h5,h6,h0,h4⟩ := check.mpr s
  have atCentre {i j} (a : inside x y h i) (e : G.Adj i j) : good i j := by
    rcases a with rfl|rfl|rfl
    · rcases (f.first _).mp e with rfl|rfl|rfl|rfl|rfl
      exacts [ab,sym hx,x0,x1,x2]
    · rcases (f.second _).mp e with rfl|rfl|rfl|rfl|rfl
      exacts [sym hy,sym ab,y2,y3,y4]
    rcases (f.third _).mp e with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [hx,hy,h4,h5,h6,h0]
  intro i j e
  by_cases a : inside x y h i
  · exact atCentre a e
  by_cases b : inside x y h j
  · exact sym (atCentre b e.symm)
  exact iff_of_false (out ⟨a,b,e⟩) (off _ a b)

omit f in
theorem complete {q : W → Ink} (ok : realizes G x y h z .closed q) :
    Vertex.Proper G q := by
  intro i j e r
  have t := (ok i j e).mp r
  simp [hit] at t

variable [DecidableEq W]

def write (p : W → Ink) (x y h : W) (a b c : Ink) :=
  Function.update (Function.update (Function.update p x a) y b) h c

theorem update (p : W → Ink) (a b c : Ink) (d : Gap) :
    realizes G x y h z d (write p x y h a b c) ↔
      Vertex.Proper (erase G (inside x y h)) p ∧ Fits (p ∘ z) d a b c := by
  have same {i} (e : ¬inside x y h i) : write p x y h a b c i = p i := by
    simp only [inside,not_or] at e
    simp [write,e.1,e.2.1,e.2.2]
  have eq : write p x y h a b c ∘ z = p ∘ z := funext fun i => same (f.far i)
  have ex : Vertex.Proper (erase G (inside x y h)) (write p x y h a b c) ↔
      Vertex.Proper (erase G (inside x y h)) p := by
    constructor
    · intro ok i j e
      rw [← same e.1,← same e.2.1]
      exact ok e
    intro ok i j e
    rw [same e.1,same e.2.1]
    exact ok e
  rw [f.read,eq,ex]
  simp [write,f.xy.ne,f.xh.ne,f.yh.ne]

omit f [DecidableEq W] in
theorem realize_iff (e : G.Adj u v) (gap : ∀ t, hit x y h z d t ↔ t = s(u, v)) :
    realizes G x y h z d p ↔ Defect G u v p := by
  constructor
  · intro ok
    refine ⟨(ok u v e).mpr ((gap _).mpr rfl),?_⟩
    intro i j l eq
    exact Sym2.eq_iff.mp ((gap _).mp ((ok i j l).mp eq))
  intro ok i j l
  rw [gap,Sym2.eq_iff]
  refine ⟨ok.2 l,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact ok.1
  exact ok.1.symm

omit [DecidableEq W] in
theorem pair : realizes G x y h z .pair p ↔ Defect G x y p :=
  realize_iff f.xy (fun _ => by simp [hit])

omit [DecidableEq W] in
theorem left : realizes G x y h z .left p ↔ Defect G h (z 0) p :=
  realize_iff ((f.third _).mpr (by simp)) (fun _ => by simp [hit])

omit [DecidableEq W] in
theorem right : realizes G x y h z .right p ↔ Defect G h (z 4) p :=
  realize_iff ((f.third _).mpr (by simp)) (fun _ => by simp [hit])

end Frame
end Triangle
end
end FourColor.Augment.Local.Port.Dual.Moment
