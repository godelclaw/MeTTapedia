import MettapediaFourColor.LocalPortAssignment
import MettapediaFourColor.StraightDemandPairs
import MettapediaFourColor.StraightPoleThreeVia
import MettapediaFourColor.StraightPolePackedSite

/-!
# Sending all bare pentagons to individual units of high degree

At a high vertex of degree d at most floor(d/2) bare pentagons
can ask for slots. This is at most three times d minus eighteen.
Each bare pentagon has at least three different destinations. Reserve
only one slot per three possible arrivals, rounding up.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary Surround.Incidence

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

def destinations (G : SimpleGraph W) [G.LocallyFinite] (p : W) : Finset W :=
  (LargeFaces G).filter (Via G p)

theorem destination_iff : h ∈ destinations G p ↔ 7 ≤ G.degree h ∧ Via G p h := by
  simp [destinations,LargeFaces]

def quota (G : SimpleGraph W) [G.LocallyFinite] (h : W) :=
  min (G.degree h - 6) ((arrivals G h + 2) / 3)

structure Routed (G : SimpleGraph W) [G.LocallyFinite] (f : W → W) : Prop where
  go : ∀ p, BareFive G p → f p ∈ destinations G p
  reserve : ∀ h, ((holes G).filter fun p => f p = h).card ≤ quota G h

theorem Routed.fit {F : W → W} (s : Routed G F) (h : W) :
    ((holes G).filter fun p => F p = h).card ≤ G.degree h - 6 :=
  (s.reserve h).trans (min_le_left _ _)

include geo in
theorem triple_capacity (rules : LastRules R) (h : W) :
    (Finset.univ.filter fun p : ↥(holes G) => h ∈ destinations G p).card ≤
    3 * (quota G h) := by
  by_cases high : 7 ≤ G.degree h
  · have seats := packed geo rules high
    have le : (Finset.univ.filter fun p : ↥(holes G) => h ∈ destinations G p).card ≤
        arrivals G h := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro p m
        exact Finset.mem_filter.mpr ⟨p.property,(destination_iff.mp
          (Finset.mem_filter.mp m).2).2⟩
      exact Subtype.val_injective.injOn
    unfold quota
    omega
  have none : (Finset.univ.filter fun p : ↥(holes G) => h ∈ destinations G p) = ∅ := by
    ext p
    simp [destination_iff,high]
  rw [none,Finset.card_empty]
  exact Nat.zero_le _

variable {F : W → W}

theorem assign_slots (f : ↥(holes G) → (Σ h, Fin (quota G h)))
    (inj : Function.Injective f) (legal : ∀ p : ↥(holes G), (f p).1 ∈ destinations G p)
    (link : ∀ p : ↥(holes G), F p = (f p).1) : Routed G F := by
  refine ⟨fun p b => ?_,fun h => ?_⟩
  · rw [show F p = (f ⟨p,mem_holes.mpr b⟩).1 from link ⟨p,mem_holes.mpr b⟩]
    exact legal _
  let slot (p : W) : ℕ := if m : p ∈ holes G then (f ⟨p,m⟩).2.val else 0
  rw [← Finset.card_range (quota G h)]
  apply Finset.card_le_card_of_injOn slot
  · intro p m
    obtain ⟨mp,eq⟩ := Finset.mem_filter.mp m
    apply Finset.mem_range.mpr
    simp only [slot,mp,↓reduceDIte]
    have key : (f ⟨p,mp⟩).1 = h := (link ⟨p,mp⟩).symm.trans eq
    rw [← key]
    exact (f ⟨p,mp⟩).2.isLt
  intro p mp q mq eq
  obtain ⟨bp,ep⟩ := Finset.mem_filter.mp mp
  obtain ⟨bq,eq'⟩ := Finset.mem_filter.mp mq
  simp only [slot,bp,bq,↓reduceDIte] at eq
  have same : (f ⟨p,bp⟩).1 = (f ⟨q,bq⟩).1 :=
    ((link ⟨p,bp⟩).symm.trans ep).trans (eq'.symm.trans (link ⟨q,bq⟩))
  apply congrArg Subtype.val (inj (a₁ := ⟨p,bp⟩) (a₂ := ⟨q,bq⟩) _)
  generalize f ⟨p,bp⟩ = m, f ⟨q,bq⟩ = n at *
  obtain ⟨u,i⟩ := m
  obtain ⟨v,j⟩ := n
  change u = v at same
  subst v
  exact congrArg (Sigma.mk u) (Fin.ext eq)

include geo in
theorem route_pin (rules : LastRules R) (marked : W → Prop)
    (single : ∀ a b, marked a → marked b → a = b)
    (target : W → W) (ok : ∀ a, marked a → target a ∈ destinations G a) :
    ∃ f, Routed G f ∧ ∀ a, BareFive G a → marked a → f a = target a := by
  classical
  obtain ⟨f,inj,hit,fixed⟩ := Port.Assignment.pin
    (fun h => quota G h) (fun p : ↥(holes G) => destinations G p)
    (triple_capacity geo rules)
    (fun p => lower_three geo rules.cov (mem_holes.mp p.property))
    (fun p => marked p) (fun a b u v => Subtype.ext (single _ _ u v))
    (fun p => target p) (fun p m => ok _ m)
  let F (a : W) := if ha : a ∈ holes G then (f ⟨a,ha⟩).1 else a
  have link (p : ↥(holes G)) : F p = (f p).1 := by simp [F,p.property]
  exact ⟨F,assign_slots f inj hit link,fun a b m =>
    (link ⟨a,mem_holes.mpr b⟩).trans (fixed _ m)⟩

include geo in
theorem route_all (rules : LastRules R) : ∃ f, Routed G f := by
  obtain ⟨f,ok,_⟩ := route_pin geo rules (fun _ => False) (by simp) id (by simp)
  exact ⟨f,ok⟩

include geo in
theorem route_any (rules : LastRules R) (bare : BareFive G p)
    (dest : h ∈ destinations G p) : ∃ f, Routed G f ∧ f p = h := by
  obtain ⟨f,ok,go⟩ := route_pin geo rules (fun x => x = p) (by simp) (fun _ => h)
    (by simpa using dest)
  exact ⟨f,ok,go p bare rfl⟩

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
