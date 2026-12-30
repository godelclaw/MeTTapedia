import MettapediaFourColor.LocalPortSwirlSpots
import MettapediaFourColor.LocalPortTriadFrame
import MettapediaFourColor.LocalPortTriadGlobal

/-!
# No linear combination of turns can produce a colouring on this sphere
-/
namespace FourColor.Augment.Local.Port.Vertex.Swirl
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Tally Tally.Triad

open Cube Loom
open Spin (wire Stable pull Solitary)
open Port.Dual Binary.Restore
variable {H : SimpleGraph Pt} {u v : Pt} {p q : Pt → Ink}


def outside := holeAt source 0

def FromTurns (f : Pt → Pt → Trit) :=
  ∃ p, ReflTransGen (Solitary outside Rim) (before 0) p ∧
    Respects outside p f ∧ Conserves source f ∧ ∀ u, f 0 u = f u 0

variable {f : Pt → Pt → Trit}

theorem anchor : outside.Adj 1 2 ∧ outside.Adj 2 7 ∧ outside.Adj 7 1 := by
  apply And.intro (limits.lower ?_)
  · exact ⟨limits.lower (by decide +kernel),limits.lower (by decide +kernel)⟩
  decide +kernel

theorem FromTurns.projects (u : FromTurns f) :
    ∃ (t : Time) (a : Trit), ∀ x, Gram.sample (spot x) f = a * sign x t := by
  obtain ⟨p,h,e,s,b⟩ := u
  obtain ⟨t,rfl⟩ := closed limits h
  have prop := ((InOrbit.stays (p := raw t) ⟨t,rfl⟩).2 limits).1
  have d : Respects outside (word t) f := e.permute prop (Spin.Mix.names (tick t))
  obtain ⟨i,j,k⟩ := anchor
  obtain ⟨a,c,l⟩ := affine_extension circle order (input t) d s b i j k
  refine ⟨t,a,fun x => ?_⟩
  rw [← values]
  unfold Gram.sample Triad.orientation field
  rw [l (spot x).ij,l (spot x).jk]
  ring

variable {I : Type} [Fintype I] {F : I → Pt → Pt → Trit}

/-- Arbitrarily many turns in either direction and arbitrarily many independent
choices from the resulting orbit. The coefficients may vanish or repeat. -/
theorem no_regular (u : ∀ i, FromTurns (F i)) (c : I → Trit) :
    ¬ Regular source (combine F c) := by
  choose t a d using fun i => (u i).projects
  obtain ⟨x,b⟩ := (barrier.reindex t a).fails c
  intro r
  apply r (spot x).ij (spot x).jk (spot x).ki
  rw [weighted_spin]
  exact (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (d i x)).trans b

theorem no_realisation (u : ∀ i, FromTurns (F i)) (c : I → Trit) :
    ¬ Realised source (combine F c) := by
  rintro ⟨b,_,h⟩
  have m (i) : Conserves source (F i) := by
    obtain ⟨p,_,_,s,_⟩ := u i
    exact s
  exact no_regular u c (Triad.necessary (weighted m c) h)

theorem normalized_input {t : Time}
    (h : ReflTransGen (Solitary outside Rim) (before 0) (raw t)) :
    FromTurns (field t) := by
  have prop := ((InOrbit.stays (p := raw t) ⟨t,rfl⟩).2 limits).1
  refine ⟨raw t,h,?_,sums _,mirrored _ _ 0⟩
  intro i j k l e f r
  have z : word t i + word t j = word t k + word t l :=
    sum_names _ (prop e) (prop f) r
  simpa only [field,extend,ite_eq_right e.1,ite_eq_right e.2.1,ite_eq_right f.1,
    ite_eq_right f.2.1,hue] using congrArg tint z

end
end FourColor.Augment.Local.Port.Vertex.Swirl
