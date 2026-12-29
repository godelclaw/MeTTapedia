import MettapediaFourColor.LocalPortResponseCount
import MettapediaFourColor.LocalPortOppositeRoute

/-!
# Move a conflict to any chosen spoke of a seven

At a seven with three consecutive fives every spoke has between
one half and eleven quarters of the openings of the middle five.
One positive count therefore makes every count positive in the
same class. The only other outcome is a full colouring in that class.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
open Triple (Blocked Lead Atlas rate dart)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

/-- The order starts with the three consecutive fives. -/
structure Profile (x : Fin 7 → ℤ) : Prop where
  left : x 0 = x 1
  right : x 2 = x 1
  inside : x 3 = x 6
  outside : x 4 = x 5
  relation : x 3 + 9 * x 4 = 23 * x 1
  low : 9 * x 1 ≤ 4 * x 4
  high : 2 * x 4 ≤ 5 * x 1

namespace Profile
variable {x : Fin 7 → ℤ} (b : Profile x)
include b

theorem range (i : Fin 7) : x 1 ≤ 2 * x i ∧ 4 * x i ≤ 11 * x 1 := by
  obtain ⟨l,r,n,f,u,v,t⟩ := b
  have cases : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 :=
    by decide +kernel
  rcases cases i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem transfer (i j : Fin 7) (h : 0 < x i) : 0 < x j := by
  have := b.range i
  have := b.range j
  omega

end Profile

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W} {J Y : Fin 7 → W}
  {p : W → Ink} {P : (W → Ink) → Prop} {S : W → Prop}
  {e a b : G.Dart} [G.LocallyFinite]

section
variable [Fintype W] [DecidableEq W] (cuts : Cuts R) (d : Blocked R S P)
include cuts d

theorem profile (f : Triple.Turn R S h J Y) : Profile (fun i => count P G h (J i)) := by
  have st : Stable (outer G h J) P := by
    apply Triple.restrict d.stable
    rintro k ((rfl|rfl|rfl)|rfl)
    exacts [f.run 2 (by decide),f.run 1 (by decide),f.run 0 (by decide),f.sh]
  have r := f.row.rims
  have step (i : Fin 7) (hi : i.val < 3) (j : Fin 5) :=
    ((r i hi).add j).five_counts d.atlas.geo.triangular
      (d.atlas.five ((r i hi).add j)) (d.at_one (f.run i hi)) d.no
  have l : count P G (J 0) h = count P G (J 0) (J 1) := step 0 (by decide) 1
  have m : count P G (J 1) (J 0) = count P G (J 1) h := step 1 (by decide) 0
  have n : count P G (J 1) h = count P G (J 1) (J 2) := step 1 (by decide) 1
  have o : count P G (J 2) (J 1) = count P G (J 2) h := step 2 (by decide) 0
  have disk := cuts f.row f.order
  have eq := Opposite.ports f.row st f.order disk d.no
  have z := ports f.row st f.order disk d.no
  have lo := Opposite.split cuts f d 4 (.inl rfl)
  constructor
  · rw [symmetric P G h (J 0), l, symmetric P G (J 0), m, symmetric P G h]
  · rw [symmetric P G h (J 2), ← o, symmetric P G (J 2), ← n, symmetric P G h]
  · omega
  · exact eq
  · exact z.2.1
  · exact lo
  · omega

end

/-- A chain can choose any spoke at a qualifying seven. Leads between
such choices may pass through the other admitted patches. -/
inductive Pass (R : Data G) (S : W → Prop) : G.Dart → G.Dart → Prop
  | carry {e a : G.Dart} : Lead R S e a → Pass R S e a
  | through {h : W} {J Y : Fin 7 → W} (f : Triple.Turn R S h J Y) (i j : Fin 7) :
      Pass R S (dart (f.row.wheel.spoke i)) (dart (f.row.wheel.spoke j))

theorem Pass.live [Fintype W] [DecidableEq W] (cuts : Cuts R) (d : Blocked R S P)
    (link : Pass R S e a) (pos : 0 < rate P e) : 0 < rate P a := by
  cases link with
  | carry l => exact pos.trans_le (l.compare d)
  | through f i j => exact (profile cuts d f).transfer i j pos

theorem transport [Finite W] (atlas : Atlas R) (cuts : Cuts R)
    (chain : Relation.ReflTransGen (Pass R S) e a) (start : Defect G e.fst e.snd p) :
    ∃ q, Vertex.Route (erase G S) p q ∧ (Vertex.Proper G q ∨ Defect G a.fst a.snd q) := by
  classical
  let _ := Fintype.ofFinite W
  let P := Vertex.Route (erase G S) p
  by_cases done : ∃ q, P q ∧ Vertex.Proper G q
  · obtain ⟨q,t,u⟩ := done
    exact ⟨q,t,.inl u⟩
  have d : Blocked R S P := ⟨atlas,.orbit _ p,fun q r ok => done ⟨q,r,ok⟩⟩
  have pos : 0 < rate P a := by
    induction chain with
    | refl => exact counted.mpr ⟨p,start,.refl⟩
    | tail _ l ih => exact l.live cuts d ih
  obtain ⟨q,u,t⟩ := counted.mp pos
  exact ⟨q,t,.inr u⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Opposite.Response
