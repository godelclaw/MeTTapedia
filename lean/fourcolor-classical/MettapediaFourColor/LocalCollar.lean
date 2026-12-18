import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalRung
import MettapediaFourColor.LocalShoreBalance
import MettapediaFourColor.LocalShift

/-!
# An embedded collar that joins independently coloured shores

A list of meetings is read directly from cuts of the original graph,
two vertices at a time. Neither shore has a prescribed boundary
colouring. Even if their initial words disagree, sufficiently many
complete passes suffice. In a reference minimal graph the smaller-map
argument supplies both shores at once, with its one zero on a rung.
-/
namespace FourColor.Augment.Local.Rails
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {I V : Type} {G : SimpleGraph V} {f k : Sym2 V → Ink}
  {C D : Frame G I} {w u : Word I} {t : Event I} {l : List (Event I)} {x y : V}

def Frame.flip (C : Frame G I) : Frame G I where
  side i := ¬ C.side i
  src := C.dst
  dst := C.src
  near := C.far
  far i a := a (C.near i)
  edge i := (C.edge i).symm
  unique i j h e := C.unique i j e h
  cover i j hi hj d := by
    obtain ⟨t,a,b⟩ := C.cover j i (Classical.byContradiction hj) hi d.symm
    exact ⟨t,b,a⟩

def paintSides (C : Frame G I) (f k : Sym2 V → Ink) (e : Sym2 V) :=
  if ∃ v ∈ e, C.side v then f e else k e

theorem read_near (a : C.side x) (y) : paintSides C f k s(x,y) = f s(x,y) :=
  ite_eq_left ⟨x,Sym2.mem_mk_left _ _,a⟩

theorem read_far (a : ¬C.side x) (e : G.Adj x y)
    (r : Shows C f w) (s : Shows C.flip k w) :
    paintSides C f k s(x,y) = k s(x,y) := by
  by_cases b : C.side y
  · rw [Sym2.eq_swap,read_near b]
    obtain ⟨i,rfl,rfl⟩ := C.cover _ _ b a e.symm
    rw [r i,← s i]
    exact congrArg k (Sym2.eq_swap ..)
  apply ite_eq_right
  rintro ⟨v,m,h⟩
  rcases Sym2.mem_iff.mp m with t|t
  · exact a (t ▸ h)
  exact b (t ▸ h)

inductive Collar : Frame G I → Frame G I → List (Event I) → Prop
  | nil (C : Frame G I) : Collar C C []
  | cons {C D E : Frame G I} {t : Event I} {l : List (Event I)}
      (a : Rung C D t) (b : Collar D E l) : Collar C E (t :: l)

theorem Collar.advance (c : Collar C D l) (x : V) (b : C.side x) : D.side x := by
  induction c with
  | nil => exact b
  | cons h _ ih => exact ih ((h.grows _).mpr (.inl b))

def Open (C : Frame G I) := ∃ w, Supplies C w

variable [Fintype V] [DecidableRel G.Adj]

theorem seam (g : Geometry G) (a : Supplies C w) (b : Supplies C.flip w) :
    TaitColorable G := by
  classical
  obtain ⟨f,h,r⟩ := a
  obtain ⟨k,j,s⟩ := b
  let v := paintSides C f k
  have good (x) : sound G v x := by
    by_cases q : C.side x
    · exact h.preserve q (fun _ z _ => read_near z _)
    constructor
    · intro y t
      rw [show v _ = _ from read_far q t r s]
      exact j.live _ q _ t
    intro i u z e d c n m p
    unfold v
    rw [read_far q e r s,read_far q d r s,read_far q c r s]
    exact j.sum _ q _ _ _ e d c n m p
  have flow : Boundary G v 0 := fun x => (good x).2
  apply (exists_taitEdgeColoring_iff_exists_nowhereZeroFlow_of_degree_eq_three g.incidentDegree).mpr
  refine ⟨_,graph_boundary g flow,?_⟩
  rintro ⟨⟨x,y⟩,e⟩
  exact (good x).1 _ e

theorem Collar.carry (c : Collar C D l) (g : Geometry G) (a : Supplies C w)
    (z : Chain l w u) : Supplies D u := by
  induction c generalizing w with
  | nil => cases z; exact a
  | cons t _ ih =>
    cases z with
    | cons h chain => exact ih (t.advance g a h) chain

omit [Fintype V] [DecidableRel G.Adj] in
theorem cap_of_single (C : Frame G I) {x y : V} (s : Single G x y f)
    (u : ¬C.side x) (v : ¬C.side y) : Open C := by
  have p : Proper G C.side f := by
    refine ⟨?_,fun i _ => s.sum i⟩
    intro i h j e z
    rcases Sym2.eq_iff.mp ((s.zero _ _ e).mp z) with d|d
    · exact u (d.1 ▸ h)
    exact v (d.1 ▸ h)
  obtain ⟨w,r⟩ := p.read
  exact ⟨_,_,p,r⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Collar.shore (c : Collar C D l) (ne : l ≠ [])
    (localFlow : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    Open C ∧ Open D.flip := by
  cases c with
  | nil => contradiction
  | cons a b =>
    obtain ⟨_,s⟩ := localFlow _ _ a.edge
    exact ⟨cap_of_single _ s (C.far _) (C.far _),
      cap_of_single _ s (fun h => h (b.advance _ ((a.grows _).mpr (.inr (.inl rfl)))))
        (fun h => h (b.advance _ ((a.grows _).mpr (.inr (.inr rfl)))))⟩

variable [Fintype I]

def Mixes (l : List (Event I)) :=
  ∀ w u, Balanced w → Balanced u → Chain l w u

theorem Collar.colour (c : Collar C D l) (g : Geometry G)
    (m : Mixes l) (a : Open C) (b : Open D.flip) : TaitColorable G := by
  obtain ⟨w,h,r⟩ := normalize g a
  obtain ⟨u,j,s⟩ := normalize g b
  exact seam g (c.carry g h (m w u r s)) j

theorem exclusion (g : Geometry G) (ls : List (List (Event I)))
    (c : Collar C D ls.flatten) (ne : ls.flatten ≠ [])
    (cover : ∀ l ∈ ls, Complete l) (long : (words I).card ≤ ls.length + 1)
    (localFlow : ∀ i j, G.Adj i j → ∃ f, Single G i j f) :
    TaitColorable G := by
  obtain ⟨a,b⟩ := c.shore ne localFlow
  exact c.colour g (fun _ _ => mixing ls cover long) a b

end
end FourColor.Augment.Local.Rails
