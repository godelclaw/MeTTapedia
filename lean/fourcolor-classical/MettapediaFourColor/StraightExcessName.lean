import MettapediaFourColor.StraightExcessRead
import MettapediaFourColor.StraightExcessSites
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

namespace Excess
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


variable (safe : PairChecks R) (h : StripRules R)
    (d : G.Dart) (num : G.degree d.fst = n + 5) (high : 7 ≤ G.degree d.fst)
local notation "z" => (places R d : Index n → W)
local notation "x" => (rim R d : Index n → View)

/-- We need a local reading only at low vertices. A high neighbour
touches no bare pentagon and contributes no mark. -/
structure Reading (R : Data G) (d : G.Dart) (u : Index n → View) (i : Index n) : Prop where
  mem : u i ∈ sites
  low : G.degree (places R d i) ≤ 6 → (u i).plain = rim R d i
  high : 7 ≤ G.degree (places R d i) → u i = blank
  name : Named G (places R d i) (places R d (i - 1)) (places R d (i + 1))
    (project (u i)).plain (project (u i))

include geo num high h safe in
theorem rim_mark : ∃ u : Index n → View, ∀ i, Reading R d u i := by
  let valid (i : Index n) (y : View) := y ∈ sites ∧
    (G.degree (z i) ≤ 6 → y.plain = x i) ∧ (7 ≤ G.degree (z i) → y = blank) ∧
    Named G (z i) (z (i - 1)) (z (i + 1)) (project y).plain (project y)
  have pick (i : Index n) : ∃ y, valid i y := by
    let e := spoke R d i
    have hi : 7 ≤ G.degree e.fst := by
      rw [show e = spoke R d i from rfl,spoke_centre]; exact high
    by_cases sm : G.degree (z i) ≤ 6
    · have good := (reading geo safe e.symm sm).1
      have t := mark geo e.symm h.toLastRules hi good
      rw [FacialStarCompletion.across_edge R geo.triangular e.symm,Dart.symm_symm,
        ← FacialStarCompletion.across_edge R geo.triangular e] at t
      simp only [e,advance geo d num,retreat geo d num] at t
      obtain ⟨y,mem,read,name⟩ := t
      refine ⟨y,mem,fun _ => read,fun g => by omega,?_⟩
      rw [name.read]
      exact name
    have no (a : W) : ¬ joint G (z i) a ∧ ¬ LastSite G (z i) a := by
      constructor <;> rintro ⟨p,hp,f,_⟩ <;> exact hp.2 ⟨_,f.symm,Nat.lt_of_not_ge sm⟩
    refine ⟨blank,blank_mem,fun g => False.elim (sm g),fun _ => rfl,
      (image_ok blank_mem).1,rfl,?_,?_,?_,?_⟩ <;>
      simp only [(no _).1,(no _).2] <;> decide
  choose u hu using pick
  exact ⟨u,fun i => ⟨(hu i).1,(hu i).2.1,(hu i).2.2.1,(hu i).2.2.2⟩⟩

end Excess

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
