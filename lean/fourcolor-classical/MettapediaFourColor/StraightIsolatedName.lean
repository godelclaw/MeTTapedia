import MettapediaFourColor.StraightIsolatedMark

/-!
# One shared name for both sides of the spoke
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {v : W} {n : ℕ}

variable (d : G.Dart) (num : G.degree d.fst = 1 + 5)
    (h : LastRules R) (high : 7 ≤ G.degree d.snd)
local notation "z₆" => (places R d : Index 1 → W)
local notation "f₆" => (rowTier R d : Index 1 → ℕ)

include geo num h high in
theorem position {p : W} (hp : BareFive G p) (e : G.Adj d.fst p) :
    ∃ r m l : Bool, View.Allowed (look R d) r m l ∧
      (G.Adj (R.vertexRotation.symm d).snd p ↔ r) ∧ (G.Adj (R.vertexRotation d).snd p ↔ l) ∧
      (¬G.Adj (R.vertexRotation d).snd p ↔ r ∨ m) ∧
      (¬G.Adj (R.vertexRotation.symm d).snd p ↔ l ∨ m) := by
  obtain ⟨i,hi⟩ := WheelNeighborhood.covers R d geo.cyclic (n := 6) num e
  have t : z₆ (-i) = p := by rw [places,neg_neg]; exact hi
  clear hi
  generalize -i = j at t
  subst p
  have b : f₆ j = 5 := (tier_of (geo.minimum_degree _)).1.mpr hp.1
  obtain ⟨z,x,y⟩ := at_zero geo d num
  have miss : ¬ G.Adj (z₆ 0) (z₆ j) := by
    rw [z]
    exact fun a => hp.2 ⟨_,a.symm,high⟩
  have off : j ≠ 0 := by
    rintro rfl
    have := hp.1
    rw [z] at this
    omega
  rw [around_adj geo d num] at miss
  rw [← x,← y,around_adj geo d num,around_adj geo d num,observe_zero geo d num]
  fin_cases j
  · exact (off rfl).elim
  · exact (miss (by decide)).elim
  · refine ⟨true,false,false,?_,by decide⟩
    exact ⟨fun _ => ⟨b,flank geo h d num 2 1 hp (by decide),
      flank geo h d num 2 3 hp (by decide),
      diagonal geo h d num 2 3 4 hp (by decide) (by decide) (by decide)⟩,
      by simp,by simp⟩
  · refine ⟨false,true,false,?_,by decide⟩
    exact ⟨by simp,fun _ => ⟨b,flank geo h d num 3 2 hp (by decide),
      flank geo h d num 3 4 hp (by decide),
      diagonal geo h d num 3 2 1 hp (by decide) (by decide) (by decide),
      diagonal geo h d num 3 4 5 hp (by decide) (by decide) (by decide)⟩,by simp⟩
  · refine ⟨false,false,true,?_,by decide⟩
    exact ⟨by simp,by simp,fun _ => ⟨b,flank geo h d num 4 5 hp (by decide),
      flank geo h d num 4 3 hp (by decide),
      diagonal geo h d num 4 3 2 hp (by decide) (by decide) (by decide)⟩⟩
  exact (miss (by decide)).elim

include geo h high in
theorem name (member : look R d ∈ View.low) :
    ∃ u, Named G d.fst (R.vertexRotation.symm d).snd (R.vertexRotation d).snd (look R d) u := by
  have b : (look R d).b = 7 := (tier_of (geo.minimum_degree _)).2.2.mpr high
  by_cases hit : ∃ p, BareFive G p ∧ G.Adj d.fst p
  · obtain ⟨p,hp,e⟩ := hit
    have six := bare_hex geo h.cov hp.1 hp.2 e.symm
    obtain ⟨r,m,l,n,v,w,i,j⟩ := position geo d six h high hp e
    obtain ⟨ok,s,t,q,k⟩ := View.read_label member b n
    obtain ⟨a,c⟩ := agree h.alone hp e (R.vertexRotation.symm d).snd
    obtain ⟨g,f⟩ := agree h.alone hp e (R.vertexRotation d).snd
    exact ⟨_,ok,s,t.trans (a.trans v).symm,k.trans (g.trans w).symm,
      (or_congr t q).trans (f.trans i).symm,(or_congr k q).trans (c.trans j).symm⟩
  obtain ⟨ok,s,t,q,k⟩ := View.read_label (r := false) (m := false) (l := false)
    member b (by simp [View.Allowed])
  have no (u : W) : ¬ joint G d.fst u ∧ ¬ LastSite G d.fst u := by
    constructor <;> rintro ⟨p,hp,e,_⟩ <;> exact hit ⟨p,hp,e⟩
  refine ⟨_,ok,s,?_,?_,?_,?_⟩ <;>
    simp only [View.stop, View.start, t,k,q,(no _).1,(no _).2] <;> decide

end
end FourColor.Augment.Local.Straight.Surround.Pay.Angle.Isolated
