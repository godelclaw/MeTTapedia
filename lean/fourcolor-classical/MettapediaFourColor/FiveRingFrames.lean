import MettapediaFourColor.FiveRingPairing

/-!
# Coordinates for a marked pentagon

A frame is an ordering of the palette with the marked pair first.
There are two shapes. The short run x,y,x,z,w uses all four colours.
The long run x,y,x,y,z uses three. An arbitrary cyclic offset is allowed.
-/
namespace FourColor.FiveRingReturn
open FiveCylinder FiveBandPalette

abbrev Frame := Colour × Colour × Colour × Colour

def good : Frame → Prop
  | (x,y,z,w) => x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w

instance (p : Frame) : Decidable (good p) := by unfold good; infer_instance

def shape (long : Bool) : Frame → Word
  | (x,y,z,w) => if long then ![x,y,x,y,z] else ![x,y,x,z,w]

def name (p : Frame) := pair p.1 p.2.1
def base : Frame := (0,1,2,3)

def orders : Frame → List Frame
  | (x,y,z,w) => [(x,y,z,w),(x,y,w,z),(y,x,z,w),(y,x,w,z),
                  (z,w,x,y),(z,w,y,x),(w,z,x,y),(w,z,y,x)]

theorem orders_complete (p q : Frame) (hp : good p) (hq : good q) (e : name p = name q) :
    q ∈ orders p := by
  have all : ∀ x y z w : Colour, good (x,y,z,w) → ∀ u v r s : Colour, good (u,v,r,s) →
      pair x y = pair u v → (u,v,r,s) ∈ orders (x,y,z,w) := by decide +kernel
  exact all _ _ _ _ hp _ _ _ _ hq e

private theorem reserve (x y z : Colour) : ∃ w, x ≠ w ∧ y ≠ w ∧ z ≠ w :=
  (by decide +kernel : ∀ x y z : Colour, ∃ w, x ≠ w ∧ y ≠ w ∧ z ≠ w) x y z

theorem normal {a : Word} (h : rim a) :
    ∃ (j : Column) (long : Bool) (p : Frame), good p ∧ readAt a j = shape long p := by
  obtain ⟨i,e⟩ := echo h
  let x := a i
  let y := a (i+1)
  let z := a (i+1+1+1)
  let w := a (i+1+1+1+1)
  have wrap : i+1+1+1+1+1 = i := by fin_cases i <;> rfl
  have xy : x ≠ y := h i
  have xz : x ≠ z := by unfold x; rw [e]; exact h _
  have xw : x ≠ w := by simpa only [wrap] using (h (i+1+1+1+1)).symm
  have zw : z ≠ w := h _
  have view : readAt a i = ![x,y,x,z,w] := by
    funext j
    fin_cases j <;> fin_cases i <;> first | rfl | exact e.symm
  by_cases yz : y = z
  · obtain ⟨u,xu,yu,wu⟩ := reserve x y w
    refine ⟨i,true,(x,y,w,u),⟨xy,xw,xu,yz.symm ▸ zw,yu,wu⟩,?_⟩
    rw [view,← yz]; rfl
  by_cases yw : y = w
  · obtain ⟨u,yu,xu,zu⟩ := reserve y x z
    refine ⟨i+1+1+1+1,true,(y,x,z,u),⟨xy.symm,yz,yu,xz,xu,zu⟩,?_⟩
    funext j
    fin_cases j <;> fin_cases i <;> first | rfl | exact e.symm | exact yw.symm
  exact ⟨i,false,(x,y,z,w),⟨xy,xz,xw,yz,yw,zw⟩,view⟩

theorem shape_key {a : Word} {long : Bool} {p : Frame} {j : Column}
    (view : readAt a j = shape long p) : Mark (name p) a := by
  rw [← read_mark j,view]
  cases long <;> exact ⟨0,rfl,rfl⟩

theorem names_equal {a b : Word} {s t : Bool} {p q : Frame} {i j : Column}
    {k : Key} (ha : rim a) (hb : rim b) (ma : Mark k a) (mb : Mark k b)
    (va : readAt a i = shape s p) (vb : readAt b j = shape t q) : name p = name q :=
  ((unique_key ha).unique (shape_key va) ma).trans ((unique_key hb).unique mb (shape_key vb))

def paint (p : Frame) : Colour → Colour := ![p.1,p.2.1,p.2.2.1,p.2.2.2]
def repaint (p q : Frame) : Frame :=
  (paint p q.1, paint p q.2.1, paint p q.2.2.1, paint p q.2.2.2)

theorem faithful {p : Frame} (h : good p) : Function.Injective (paint p) := by
  have all : ∀ a b c d : Colour, good (a,b,c,d) →
      ∀ i j, paint (a,b,c,d) i = paint (a,b,c,d) j → i = j := by decide +kernel
  exact fun {i j} => all _ _ _ _ h i j

theorem repaint_shape (p q : Frame) (t : Bool) :
    paint p ∘ shape t q = shape t (repaint p q) := by
  funext i
  cases t <;> fin_cases i <;> rfl

theorem repaint_joins {p : Frame} (g : good p) {a b : Word} (h : joins a b) :
    joins (paint p ∘ a) (paint p ∘ b) := by
  have inj {i j : Colour} : i ≠ j → paint p i ≠ paint p j := (faithful g).ne
  exact ⟨fun i => inj (h.1 i),fun i => inj (h.2.1 i),
    fun i => ⟨inj (h.2.2 i).1,inj (h.2.2 i).2⟩⟩

end FourColor.FiveRingReturn
