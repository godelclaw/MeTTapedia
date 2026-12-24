import MettapediaFourColor.LocalPortDispatch

/-!
# Selecting an opening before seeing its colouring

Take an inclusion-minimal nonempty set of input edges still able
to send both exits back into the set. In any blocked exterior class
the inputs of maximum count in this set can still send both exits
back among themselves. Minimality makes every input a maximum.
Hence the extra count at every internal source vanishes.

Choose any one such source by geometry alone. Every opening there
therefore has a route to a full colouring. Counts from different
Kempe classes never have to be combined.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Triple
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Triangle.Frame (write writes restore)
variable {W : Type} {G : SimpleGraph W} {p q : W → Ink} {x y u v s : W}
  {z : Fin 7 → W} {P : (W → Ink) → Prop}
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open FourColor.Augment.Local.Port.Wheel
variable {R : Data G} {h : W} {J Y : Fin 7 → W}
  {S : W → Prop} {r : Fin 6 → W} {e a b : G.Dart}
variable [G.LocallyFinite]

variable {A C : Finset G.Dart} {w : G.Dart}

def Circulates (R : Data G) (S : W → Prop) (A : Finset G.Dart) : Prop :=
  ∀ e ∈ A, ∃ a ∈ A, ∃ b ∈ A, ∃ w, Dispatch R S e a b w

structure Core (R : Data G) (S : W → Prop) (C : Finset G.Dart) : Prop where
  live : C.Nonempty
  closed : Circulates R S C
  least : ∀ L ⊆ C, L.Nonempty → Circulates R S L → C ⊆ L

theorem Circulates.core (f : Circulates R S A) (ha : A.Nonempty) :
    ∃ C ⊆ A, Core R S C := by
  classical
  let L := A.powerset.filter fun T => T.Nonempty ∧ Circulates R S T
  have mem (T : Finset G.Dart) : T ∈ L ↔ T ⊆ A ∧ T.Nonempty ∧ Circulates R S T := by
    simp [L]
  obtain ⟨C,c,small⟩ := L.exists_min_image Finset.card ⟨A,(mem A).mpr ⟨by rfl,ha,f⟩⟩
  obtain ⟨sub,ne,run⟩ := (mem C).mp c
  refine ⟨C,sub,ne,run,?_⟩
  intro T tc nt g
  have lt := small T ((mem T).mpr ⟨tc.trans sub,nt,g⟩)
  exact (Finset.eq_of_subset_of_card_le tc lt).ge

namespace Core
variable (c : Core R S C)
include c

theorem flat [Fintype W] [DecidableEq W] (d : Blocked R S P) (he : e ∈ C) (ha : a ∈ C) :
    rate P a ≤ rate P e := by
  classical
  obtain ⟨i,hi,maxi⟩ := C.exists_max_image (rate P) c.live
  let M := C.filter fun t => rate P t = rate P i
  have top (t : G.Dart) : t ∈ M ↔ t ∈ C ∧ rate P t = rate P i := by simp [M]
  have sub : M ⊆ C := Finset.filter_subset _ _
  have live : M.Nonempty := ⟨i,(top i).mpr ⟨hi,rfl⟩⟩
  have run : Circulates R S M := by
    intro t ht
    obtain ⟨tc,eq⟩ := (top t).mp ht
    obtain ⟨l,hl,r',hr,z,f⟩ := c.closed t tc
    have tight := f.tight d ((maxi l hl).trans_eq eq.symm) ((maxi r' hr).trans_eq eq.symm)
    exact ⟨l,(top l).mpr ⟨hl,tight.1.trans eq⟩,
      r',(top r').mpr ⟨hr,tight.2.1.trans eq⟩,z,f⟩
  have eq := ((top e).mp (c.least M sub live run he)).2
  exact (maxi a ha).trans_eq eq.symm

theorem zero [Fintype W] [DecidableEq W] (d : Blocked R S P)
    (he : e ∈ C) (ha : a ∈ C) (hb : b ∈ C) (f : Dispatch R S e a b w) :
    rate P w = 0 :=
  (f.tight d (c.flat d he ha) (c.flat d he hb)).2.2

theorem colour [Finite W] (atlas : Atlas R)
    (he : e ∈ C) (ha : a ∈ C) (hb : b ∈ C) (f : Dispatch R S e a b w)
    (start : Defect G w.fst w.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  classical
  let _ := Fintype.ofFinite W
  by_contra miss
  let P := Vertex.Route (erase G S) p
  have d : Blocked R S P := ⟨atlas,.orbit _ _,fun q r ok => miss ⟨q,r,ok⟩⟩
  exact (c.zero d he ha hb f).not_gt (counted.mpr ⟨p,start,.refl⟩)

end Core

theorem Circulates.choose [Finite W] (f : Circulates R S A) (ha : A.Nonempty)
    (atlas : Atlas R) :
    ∃ w : G.Dart, Touch S w ∧
      (∃ e ∈ A, ∃ a ∈ A, ∃ b ∈ A, Dispatch R S e a b w) ∧
      ∀ p, Defect G w.fst w.snd p → ∃ q, Vertex.Route (erase G S) p q ∧ Vertex.Proper G q := by
  obtain ⟨C,sub,c⟩ := f.core ha
  obtain ⟨e,he⟩ := c.live
  obtain ⟨a,ma,b,mb,w,l⟩ := c.closed e he
  exact ⟨w,l.touch,⟨e,sub he,a,sub ma,b,sub mb,l⟩,fun _ => c.colour atlas he ma mb l⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Triple
