import MettapediaFourColor.StraightRidgeBlank
import MettapediaFourColor.StraightIsolatedCycle

/-!
# Record the same neighbouring pentagon in both readings
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction hiding none
open Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

namespace Ridge
open View

attribute [local instance] Classical.propDecidable
variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

include geo in
theorem mark (d : G.Dart) (h : LastRules R) (high : 7 ≤ G.degree d.snd)
    (member : look R d ∈ localViews) :
    ∃ u, u ∈ sites ∧ u.plain = look R d ∧
      Named G d.fst (R.vertexRotation.symm d).snd (R.vertexRotation d).snd
        (project (look R d)) (project u) := by
  have b : (look R d).b = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr high
  by_cases hit : ∃ p, BareFive G p ∧ G.Adj d.fst p
  · obtain ⟨p,hp,e⟩ := hit
    have six := bare_hex geo h.cov hp.1 hp.2 e.symm
    obtain ⟨r,m,l,n,v,w,i,j⟩ := position geo d six h high hp e
    obtain ⟨ok,s,t,_,k,norm,mid⟩ := read_mark member b n
    obtain ⟨a,c⟩ := agree h.alone hp e (R.vertexRotation.symm d).snd
    obtain ⟨g,f⟩ := agree h.alone hp e (R.vertexRotation d).snd
    exact ⟨_,ok,s,(image_ok ok).1,norm,t.trans (a.trans v).symm,k.trans (g.trans w).symm,
      (or_congr t mid).trans (f.trans i).symm,(or_congr k mid).trans (c.trans j).symm⟩
  obtain ⟨ok,s,t,_,k,norm,mid⟩ := read_mark (r := false) (m := false) (l := false)
    member b (by simp [View.Allowed])
  have no (u : W) : ¬ joint G d.fst u ∧ ¬ LastSite G d.fst u := by
    constructor <;> rintro ⟨p,hp,e,_⟩ <;> exact hit ⟨p,hp,e⟩
  refine ⟨_,ok,s,(image_ok ok).1,norm,?_,?_,?_,?_⟩ <;>
    simp only [View.stop, View.start, mid,(no _).1,(no _).2] <;>
    simp [project,t,k]


variable (quiet : Quiet G) (safe : PairChecks R) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)

include geo quiet num high h safe in
theorem rim_mark (i : Index n) :
    ∃ u, u ∈ sites ∧ u.plain = x i ∧
      Named G (z i) (z (i - 1)) (z (i + 1)) (project (x i)) (project u) := by
  let e := spoke R d i
  have hi : 7 ≤ G.degree e.fst := by
    rw [show e = spoke R d i from rfl,spoke_centre]; exact high
  have good : look R e.symm ∈ localViews := by
    by_cases sm : G.degree e.snd ≤ 6
    · exact (reading geo quiet safe e.symm sm).1
    exact (blank geo quiet e.symm hi (show 7 ≤ G.degree e.snd by omega)).2
  have t := mark geo e.symm h.toLastRules hi good
  rw [FacialStarCompletion.across_edge R geo.triangular e.symm,Dart.symm_symm,
      ← FacialStarCompletion.across_edge R geo.triangular e] at t
  simp only [e,advance geo d num,retreat geo d num] at t
  exact t

end Ridge

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
