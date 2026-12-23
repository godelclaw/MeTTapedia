import Mettapedia.Combinatorics.WitnessRigidity.GraphFlatReadings

/-!
# Counting collisions at a fixed pair of parameters and vertical sum
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
open scoped Classical
open Finset Module Cross Cross.Ternary
variable {I J Y : Type*} [AddCommGroup Y] [Module F Y]

abbrev Source (I J : Type*) := Pencil.Source I Bool F × Cube J
abbrev Tag (I : Type*) := Vec I × (I → Bool × Bool)
abbrev Double (I J : Type*) := Source I J × Source I J

def observe (P : Vec I → Y) (M : Family I J Y) (x : Source I J) :=
  obs P M (signsOf x.1.1) x.1.2 (signsOf x.2)

def tag (p : Double I J) : Tag I := Pencil.tag (p.1.1,p.2.1)

def horizontal (p : Double I J) := (p.1.2,p.2.2)

def left (t : Tag I) : Vec I := fun i => sign (t.2 i).1
def right (t : Tag I) : Vec I := fun i => sign (t.2 i).2

def vertical (M : Family I J Y) (t : Vec I) :=
  (M t).comp (LinearMap.inl F (Vec I) (Vec J))

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {P : Vec I → Y} {M : Family I J Y}

def collisions (P : Vec I → Y) (M : Family I J Y) :=
  (univ ×ˢ univ).filter (fun p : Double I J => observe P M p.1 = observe P M p.2)

def sectionAt (P : Vec I → Y) (M : Family I J Y) (t : Tag I) :=
  (collisions P M).filter (fun p => tag p = t)

variable {t : Tag I} {x y : Double I J}

theorem extract (r : x ∈ sectionAt P M t) :
    x.1.1.2 + x.2.1.2 = t.1 ∧
    obs P M (left t) x.1.1.2 (signsOf x.1.2) = obs P M (right t) x.2.1.2 (signsOf x.2.2) := by
  obtain ⟨z,rfl⟩ := mem_filter.mp r
  exact ⟨rfl,(mem_filter.mp z).2⟩

theorem order (h : Midpoint M) (g : Kernel M) (P : Vec I → Y) (t : Tag I) :
    #((sectionAt P M t).image horizontal) ≤ 2 ^ Fintype.card J := by
  apply pairs P h g (left t) (right t) t.1
  intro u hu
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  simp only [relation,mem_filter]
  exact ⟨mem_univ _,_,_,extract hx⟩

theorem unique (r : x ∈ sectionAt P M t) (u : y ∈ sectionAt P M t)
    (e : horizontal x = horizontal y) (a : x.1.1.2 = y.1.1.2) : x = y := by
  have b := Pencil.recover (x.1.1,x.2.1) (y.1.1,y.2.1)
    ((mem_filter.mp r).2.trans (mem_filter.mp u).2.symm) a
  exact Prod.ext (Prod.ext (Prod.mk.inj b).1 (Prod.mk.inj e).1)
    (Prod.ext (Prod.mk.inj b).2 (Prod.mk.inj e).2)

end Mettapedia.Combinatorics.WitnessRigidity.GraphFlat
