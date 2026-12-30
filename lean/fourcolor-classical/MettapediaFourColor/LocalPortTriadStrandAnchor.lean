import MettapediaFourColor.LocalPortTriadStrandTrace

/-!
# The two ends of the fault move together in both outside fields
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Triad
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore Gram
namespace Strand
variable {W : Type} {G : SimpleGraph W} {i j k : W} {s t : Spot G}
  {a b c : W → W → Trit} {U V : Spot G → Prop}

variable {x : W} {z : Fin 5 → W} {m : Fin 5} {p q l : W → Ink}

def pivot (d : Blink.Disk G x z) (m : Fin 5) : Spot G :=
  ⟨x,z m,z (m + 1),d.center m,d.rim m,(d.center (m + 1)).symm⟩

theorem anchored (d : Blink.Disk G x z) (h : Input G x z m q)
    (u : a x (z (m + 1)) ≠ 0) (v : c x (z (m + 1)) ≠ 0) :
    Rooted a (extend x q) c (pivot d m) := by
  have e : side (pivot d m) x (z (m + 1)) := (side.ki (pivot d m)).turn
  constructor
  · exact (adjacent_zero d h (pivot d m).ij (pivot d m).jk (pivot d m).ki).mpr e.2
  intro t y
  have k := (adjacent_zero d h t.ij t.jk t.ki).mp y
  have f : side t x (z (m + 1)) := ⟨e.1,k⟩
  exact ⟨⟨x,_,e,f,u⟩,⟨x,_,e,f,v⟩⟩

def offset (a : W → W → Trit) (i j : W) := a i j + 1

theorem offset_symm (h : ∀ i j, a i j = a j i) (i j) :
    offset a i j = offset a j i := by simp only [offset,h i j]

theorem offset_sum (h : Conserves G a) : Conserves G (offset a) := by
  intro i j k d e f
  have q : ∀ x y z : Trit, x + y + z = 0 →
      x + 1 + (y + 1) + (z + 1) = 0 := by decide +kernel
  exact q _ _ _ (h d e f)

theorem offset_read (t : Spot G) (a : W → W → Trit) :
    Gram.sample t (offset a) = Gram.sample t a := by
  simp [Gram.sample,orientation,offset]

def shifts (x : W) (p : W → Ink) := offset (extend x p)

theorem standard (d : Blink.Disk G x z)
    (u : Input G x z (m + 2) p) (h : Input G x z m q) (v : Input G x z (m + 3) l) :
    Rooted (shifts x p) (extend x q) (shifts x l) (pivot d m) := by
  have s : ∀ t : Fin 5, spoke (letter (t+1-(t+2))) + 1 ≠ 0 ∧
      spoke (letter (t+1-(t+3))) + 1 ≠ 0 := by decide +kernel
  apply anchored d h
  · simpa only [shifts,offset,extend,ite_true,u.row _] using (s m).1
  · simpa only [shifts,offset,extend,ite_true,v.row _] using (s m).2

end Strand

end
end FourColor.Augment.Local.Port.Vertex.Tally.Triad
