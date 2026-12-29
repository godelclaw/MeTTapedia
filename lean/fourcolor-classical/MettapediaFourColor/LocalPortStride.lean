import MettapediaFourColor.LocalPortPairedLink
import MettapediaFourColor.LocalPortDivide

/-!
# Shifting the pairing in a fan

Read the boundary as L, A, X₁, A₁, ..., Xₙ, Aₙ, R, M.
The two petals in column i touch the side Xᵢ. Their other
outside neighbours are the posts on the left and right.
The hub sees L, R and M as well as the entire path of petals.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
open SimpleGraph Mettapedia.GraphTheory.FourColor
open Packs (spare avoids)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

section

/-- Each column records the side colour, then the right post colour. -/
def Column (h l a : Ink) (g v : Pair) :=
  Step (h,g.1) l v ∧ v.1 ≠ a ∧ v.2 ≠ g.2

inductive Fit (h : Ink) : Ink → Ink → List Pair → Ink → List Pair → Prop
  | stop {l a r} : l ≠ r → Fit h l a [] r []
  | next {l a s r g v us} : Column h l a g v →
      Fit h v.2 g.2 s r us → Fit h l a (g::s) r (v::us)

variable {h l r a x m : Ink} {g v : Pair} {s us : List Pair}

theorem Fit.size (f : Fit h l a s r us) : s.length = us.length := by
  induction f with
  | stop => rfl
  | next _ _ ih => simp [ih]

def bar (h : Ink) (g : Pair) : Pair := (h,g.1)

theorem at_posts (all : ∀ g ∈ s, g.2 = h)
    (painted : Paint l (s.map (bar h)) r us) : Fit h l h s r us := by
  induction s generalizing l us with
  | nil =>
    cases painted with
    | nil e => exact .stop e
  | cons g s ih =>
    cases painted with
    | cons step tail =>
      have post := all g (.head _)
      refine .next ⟨step,step.2.1.1,by rw [post]; exact step.2.2.2.1⟩ ?_
      rw [post]
      exact ih (fun i mi => all i (.tail _ mi)) tail

/-- From here to the far end, repeat the same ordered pair. -/
theorem repeat_tail (la : l ≠ a) (lx : l ≠ x) (lm : l ≠ m) (mx : m ≠ x) (ma : m ≠ a)
    (same : ∀ g ∈ s, g = (x, a)) :
    Fit x m a s l (s.map fun _ => (l,m)) := by
  induction s with
  | nil => exact .stop lm.symm
  | cons g s ih =>
    have e := same g (.head _)
    subst g
    exact .next ⟨⟨lm.symm,⟨lx,lx⟩,lm,mx,mx⟩,la,ma⟩ (ih fun i mi => same i (.tail _ mi))

/-- After just the first post changes colour, the common side colour
can be used at the hub. Start with the old post colour and pair the
remaining sites starting one position later. -/
theorem shift (la : l ≠ a) (lx : l ≠ x) (lm : l ≠ m)
    (ax : a ≠ x) (mx : m ≠ x) (ma : m ≠ a) (same : ∀ g ∈ s, g = (x, a)) :
    Fit x l m ((x,a)::s) l ((a,m)::s.map fun _ => (l,m)) :=
  .next ⟨⟨la,⟨ax,ax⟩,ma.symm,mx,mx⟩,ma.symm,ma⟩ (repeat_tail la lx lm mx ma same)

end

/-!
## Lifting a fan calculation to an actual graph

A layout specifies the incident edges to check and which vertices
belong to the hole. Boundary vertices may coincide. All appearances
are read from one function on the vertices.
-/
section

variable {W : Type}

/-- In this layout the field `t.h` stores the right post of column t.
The hub h stays fixed throughout the row. -/
inductive Row (G : SimpleGraph W) (h : W) : W → W → List (Tile W) → W → Prop
  | stop {l a r} : Row G h l a [] r
  | next {l a r} {t : Tile W} {s : List (Tile W)} :
      (∀ j, G.Adj t.u j → j = l ∨ j = a ∨ j = h ∨ j = t.x ∨ j = t.v) →
      (∀ j, G.Adj t.v j → j = t.u ∨ j = t.h ∨ j = h ∨ j = t.x ∨ j = front r s) →
      Row G h t.v t.h s r → Row G h l a (t::s) r

def Hole (h : W) (s : List (Tile W)) (y : W) : Prop := y = h ∨ y ∈ sites s
def read (p : W → Ink) (t : Tile W) : Pair := (p t.x, p t.h)

structure Layout (G : SimpleGraph W) (h l a : W) (s : List (Tile W)) (r m : W) : Prop where
  row : Row G h l a s r
  hub : ∀ j, G.Adj h j → j ∈ sites s ∨ j = l ∨ j = r ∨ j = m
  fresh : h ∉ sites s
  simple : (sites s).Nodup
  left : ¬ Hole h s l
  post : ¬ Hole h s a
  right : ¬ Hole h s r
  middle : ¬ Hole h s m
  rim : ∀ t ∈ s, ¬ Hole h s t.x ∧ ¬ Hole h s t.h

variable {G : SimpleGraph W} {h l r a m : W} {s : List (Tile W)}
  {p q : W → Ink} {b : Ink} {us : List Pair}

theorem Row.check (row : Row G h l a s r)
    (col : Fit (q h) (q l) (q a) (s.map (read q)) (q r) (s.map (inks q))) :
    q l ≠ q (front r s) ∧ ∀ i ∈ sites s, q i ≠ q h ∧ ∀ j, G.Adj i j → q i ≠ q j := by
  induction row with
  | stop =>
    cases col with
    | stop e => exact ⟨e,by simp [sites]⟩
  | @next l a r t s left right _ ih =>
    cases col with
    | next col tail =>
      obtain ⟨prev,rest⟩ := ih tail
      change Column (q h) (q l) (q a) (read q t) (inks q t) at col
      simp only [Column, Step, Free, read, inks] at col
      obtain ⟨⟨lu,⟨uh,ux⟩,uv,vh,vx⟩,ua,va⟩ := col
      refine ⟨lu,?_⟩
      intro i mi
      simp only [sites, List.mem_cons] at mi
      rcases mi with rfl|rfl|mi
      · refine ⟨uh,?_⟩
        intro j e
        rcases left j e with rfl|rfl|rfl|rfl|rfl
        exacts [lu.symm,ua,uh,ux,uv]
      · refine ⟨vh,?_⟩
        intro j e
        rcases right j e with rfl|rfl|rfl|rfl|rfl
        exacts [uv.symm,va,vh,vx,prev]
      exact rest i mi

/-- All petals and the hub are filled without any further change
to the given exterior. The ordered colours can be read back. -/
theorem Layout.lift (layout : Layout G h l a s r m)
    (ok : Vertex.Proper (erase G (Hole h s)) p)
    (bl : b ≠ p l) (br : b ≠ p r) (bm : b ≠ p m)
    (f : Fit b (p l) (p a) (s.map (read p)) (p r) us) :
    ∃ q, Agrees (Hole h s) p q ∧ Vertex.Proper G q ∧ q h = b ∧ s.map (inks q) = us := by
  let c (i : W) := if i = h then b else p i
  obtain ⟨q,stay,eq⟩ := write c layout.simple ((List.length_map _).symm.trans f.size)
  have hub : q h = b := (stay h layout.fresh).trans (ite_eq_left rfl)
  have agree : Agrees (Hole h s) p q := fun i hi =>
    (stay i (fun m => hi (.inr m))).trans (ite_eq_right (fun e => hi (.inl e)))
  have read_eq : s.map (read q) = s.map (read p) := by
    refine List.map_congr_left ?_
    intro t mt
    exact Prod.ext (agree t.x (layout.rim t mt).1) (agree t.h (layout.rim t mt).2)
  have paintQ : Fit (q h) (q l) (q a) (s.map (read q)) (q r) (s.map (inks q)) := by
    rw [hub,agree l layout.left,agree a layout.post,read_eq,agree r layout.right,eq]
    exact f
  have check := (layout.row.check paintQ).2
  have centre (i) (e : G.Adj h i) : q h ≠ q i := by
    rcases layout.hub i e with mi|rfl|rfl|rfl
    · exact (check i mi).1.symm
    · rwa [hub,agree _ layout.left]
    · rwa [hub,agree _ layout.right]
    · rwa [hub,agree _ layout.middle]
  refine ⟨q,agree,?_,hub,eq⟩
  intro i j ij
  by_cases u : Hole h s i
  · rcases u with rfl|mi
    · exact centre _ ij
    exact (check i mi).2 j ij
  by_cases v : Hole h s j
  · rcases v with rfl|mj
    · exact (centre _ ij.symm).symm
    exact ((check j mj).2 i ij.symm).symm
  rw [agree _ u,agree _ v]
  exact ok ⟨u,v,ij⟩
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
