import MettapediaFourColor.LocalPortTernaryMulti

/-!
# Request a joint boundary at a triangle of pentagons

Retain petals 0, 3 and 4. The hidden petals 1 and 2 and the
centre see respectively the triples 012, 234 and 450 of the
six-site boundary. A request can be met by filling the triangle
or by reaching the exact requested word on one common exterior.
-/
namespace FourColor.Augment.Local.Port.Wheel.Parallel
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Dual RimWord
open Crown (ink)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace Ternary
namespace ThreeFives
open EvenWheelBoundaryReading

def shell : Layout 0 6 := ⟨![1,1,1,2,1],![0,1,2,3,5]⟩
def keep : Index 0 → Bool := ![true,false,false,true,true]

theorem numbered : Row.Numbered shell := by
  refine ⟨⟨by decide +kernel,by decide +kernel⟩,?_⟩
  intro i
  fin_cases i <;> decide +kernel

theorem plan : MultiArc.Plan keep shell := by
  refine ⟨numbered.eq ▸ Row.ordered numbered.1,?_⟩
  intro i
  fin_cases i <;> decide +kernel

abbrev Fills := MultiArc.Ready keep shell
abbrev Can (t w : Word 6) := Fills w ∨ w = t

def target (t : Word 6) :=
  allOf 5 (List.finRange 6) fun i => mark i (t i)

theorem target_read (t w : Word 6) (hw : Fixed.Anchored w) (ok : Proper w) :
    Seen (target t) w ↔ w = t := by
  simp only [target,seen_all,List.mem_finRange,forall_const,seen_mark hw ok,funext_iff]

def base := touching keep shell

theorem base_sound : Sound Fills base := touching_sound keep shell

theorem request_sound (t : Word 6) : Sound (Can t) (base ||| target t) := by
  intro w hw ok yes
  rw [seen_or,target_read t w hw ok] at yes
  rcases yes with h|h
  · intro W fin H z ring p hp read
    obtain ⟨q,r,c⟩ := base_sound w hw ok h ring p hp read
    exact ⟨q,r,.inl c⟩
  exact stop (.inr h)

def first := sweep 5 base (rounds 5 1)

/-- The domain uses one pass on the unaugmented filling test. -/
def Live (w : Word 6) :=
  Fixed.Anchored w ∧ Proper w ∧ ¬Seen first w

theorem force (t : Word 6)
    (test : check 5 (sweep 5 (base ||| target t) (rounds 5 1)) = 0) :
    ∀ w, Proper w → Reaches (Can t) w :=
  route (sweep_sound _ (request_sound t)) test

end ThreeFives
end Ternary
end
end FourColor.Augment.Local.Port.Wheel.Parallel
