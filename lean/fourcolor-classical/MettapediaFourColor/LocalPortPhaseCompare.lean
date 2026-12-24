import MettapediaFourColor.LocalPortPhaseFlow

/-!
# Exact control of which comparisons may change

Write four colours as two bits. Fix the new first bits, leave the
old second bits in place and mark every edge where both bits agree.
Each mark requests one change of comparison. The only other changes
allowed are on a specified network of edges whose first bits differ.

Route the requests together in the cubic graph. Integration on the
sphere turns the resulting closed field into one change of the second
bit on faces. The reverse implication uses the same face differences.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
open SimpleGraphDartRotation GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {D : Data K} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {H : SimpleGraph (Face D)} (a : ReadsGraph D H) (g : Geometry K)
  {z : V → F2} {U : Finset V} (state : Narrow K z U)
  {P : Face D → Ink} {X Y : Face D} {B : Face D → F2}


variable {s t : Face D → F2} {F : SimpleGraph V}

def free (D : Data K) (B : Face D → F2) : SimpleGraph V :=
  support K (Clock.diff (Cap.side D (pack B 0)))

def request (D : Data K) (B s : Face D → F2) (e : Sym2 V) : Ink :=
  if Clock.diff (Cap.side D (pack B s)) e = 0 then (0,1) else 0

def Within (D : Data K) (F : SimpleGraph V) (B s t : Face D → F2) :=
  ∀ d : K.Dart, ¬ F.Adj d.fst d.snd → B (left D d) ≠ B (outer D d) →
    t (left D d) + t (outer D d) = s (left D d) + s (outer D d)

theorem free_at (d : K.Dart) :
    (free D B).Adj d.fst d.snd ↔ B (left D d) ≠ B (outer D d) := by
  change (K.Adj d.fst d.snd ∧ Clock.diff (Cap.side D (pack B 0)) d.edge ≠ 0) ↔ _
  rw [diff_at,ne_eq,ink_zero]
  simp [d.adj,pack,outer]

theorem request_at (d : K.Dart) :
    request D B s d.edge =
      if B (left D d) = B (outer D d) ∧ s (left D d) = s (outer D d)
      then (0,1) else 0 := by
  rw [request,diff_at]
  simp [pack,outer,show ∀ x y : F2, x+y = 0 ↔ x = y by decide +kernel]

theorem changed_iff (i j k l : F2) :
    i + j = (if k = l then 1 else 0) ↔ k+i ≠ l+j := by
  exact (show ∀ i j k l : F2, i + j = (if k = l then 1 else 0) ↔
    k+i ≠ l+j by decide +kernel) i j k l

include a in
theorem apply_changes (sub : F ≤ free D B) {l : Sym2 V → Ink}
    (w : Agrees K F (request D B s) l) (q : Face D → Ink)
    (pot : ∀ d : K.Dart, q (left D d) + q (outer D d) = l d.edge) :
    ∃ t, Vertex.Proper H (pack B t) ∧ Within D F B s t := by
  refine ⟨fun i => s i + (q i).2,packed.mpr ?_,?_⟩
  · intro i j e
    obtain ⟨d,rfl,rfl⟩ := (a _ _).mp e.1
    have same : B (left D d) = B (outer D d) := e.2
    have off : ¬ F.Adj d.fst d.snd := fun h => (free_at d).mp (sub h) same
    have eq := congrArg Prod.snd (((pot d).trans (w d.adj off)).trans
      (request_at (D := D) (B := B) (s := s) d))
    apply (changed_iff _ _ _ _).mp
    by_cases h : s (left D d) = s (outer D d) <;> simpa [same,h] using eq
  intro d off ne
  have eq := congrArg Prod.snd (((pot d).trans (w d.adj off)).trans
      (request_at (D := D) (B := B) (s := s) d))
  have zero : (q (left D d)).2 + (q (outer D d)).2 = 0 := by
    simpa [ne] using eq
  rw [add_add_add_comm,zero,add_zero]

include a in
theorem extract_changes (proper : Vertex.Proper H (pack B t)) (w : Within D F B s t) :
    Agrees K F (request D B s) (Clock.diff (Cap.side D (pack 0 (t+s)))) := by
  intro i j e off
  let d : K.Dart := ⟨(i,j),e⟩
  change Clock.diff _ d.edge = request D B s d.edge
  rw [diff_at,request_at]
  have adj := (a _ _).mpr ⟨d,rfl,rfl⟩
  have calc₂ : ∀ u v x y : F2, x ≠ y →
      x + u + (y + v) = (if u = v then 1 else 0) := by decide +kernel
  by_cases same : B (left D d) = B (outer D d)
  · have ne := packed.mp proper (show (ties H B).Adj _ _ from ⟨adj,same⟩)
    have eq := calc₂ (s (left D d)) (s (outer D d)) _ _ ne
    by_cases h : s (left D d) = s (outer D d) <;>
      simpa [pack,← show outer D d = left D d.symm from rfl,same,h,Prod.ext_iff] using eq
  have eq := w d off same
  have zero : ∀ u v x y : F2, x + y = u + v → x + u + (y + v) = 0 := by decide +kernel
  simpa [same,pack,← show outer D d = left D d.symm from rfl,Prod.ext_iff] using
    zero _ _ _ _ eq

include sphere a g in
theorem repair_iff (sub : F ≤ free D B) :
    (∃ t, Vertex.Proper H (pack B t) ∧ Within D F B s t) ↔
    Balanced F (amount K (request D B s)) := by
  have b : Boundary K (request D B s) (amount K (request D B s)) :=
    fun _ _ _ _ ij ik il jk jl kl => (amount_at g ij ik il jk jl kl).symm
  rw [← completion g (F := F) (fun _ _ h => (sub h).1) b]
  constructor
  · rintro ⟨t,ok,w⟩
    exact ⟨_,conservation D sphere g _,extract_changes a ok w⟩
  rintro ⟨l,c,w⟩
  obtain ⟨q,hq⟩ := FaceCut.integrate D sphere g c
  exact apply_changes a sub w q hq

include sphere a g state in
theorem joint_gain (sub : F ≤ free D B) (ok : Balanced F (amount K (request D B s))) :
    ∃ t, Better K z t := by
  obtain ⟨t,w,_⟩ := (repair_iff sphere a g sub).mpr ok
  exact gain_of_tait g state (a.colour sphere g w)

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase
