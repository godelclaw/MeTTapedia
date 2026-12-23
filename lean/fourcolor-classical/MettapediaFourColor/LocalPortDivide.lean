import MettapediaFourColor.LocalPortWindow

/-!
# Separating a chosen turn from the rest of a patch boundary

Follow the changes of a binary face label in the exterior. Close a
path between two of its odd ends by a path inside the patch. The
resulting potential splits the boundary into two intervals. It is
constant along each actual Kempe component of the chosen difference.
Several such separators can be used on one colouring.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24TwoEdgeCutMinimality
open GoertzelV24OrbitFaceCyclicOrder GoertzelV24BridgelessFaceTwoSided
open GoertzelV24TwoDefectParity
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {D : Data G} (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)
  {u : Face D} {m n : G.Dart} {p q : Face D → Ink} {f h : Sym2 V → Ink}

open RimWord
variable {k : ℕ} [NeZero k] {S : V → Prop} {d : Fin k → G.Dart} {i j : Fin k}

def Separates {W : Type} (H : SimpleGraph W) (p : W → Ink) (a : Ink)
    (z : Fin k → W) (i j : Fin k) :=
  ∃ b : W → F2, (∀ ⦃x y⦄, H.Adj x y → bit a (p x) = bit a (p y) → b x = b y) ∧
    ∀ r, b (z r) ≠ 0 ↔ between i j r

def Divides {W : Type} (H : SimpleGraph W) (z : Fin k → W) :=
  ∀ (p : W → Ink) (a : Ink) (i : Fin k), Turn (p ∘ z) a i →
    ∃ j, j ≠ i ∧ Turn (p ∘ z) a j ∧ Separates H p a z i j

namespace PortRing

variable (b : PortRing D S d)

include b sphere in
theorem separate (g : Geometry G)
    (jump : p (left D (d i)) ≠ p (left D (d (i + 1)))) :
    ∃ j, j ≠ i ∧ p (left D (d j)) ≠ p (left D (d (j+1))) ∧
      ∃ q : Face D → Ink,
        (∀ ⦃x y⦄, (Outside D S).Adj x y → p x = p y → q x = q y) ∧
        ∀ r, q (left D (d r)) + q (left D (d (r+1))) =
          pin (d i).fst (0,1) (d r).fst + pin (d j).fst (0,1) (d r).fst := by
  let z := zeroPatch D S p
  have nz : amount G z (d i).fst ≠ 0 := by
    unfold z
    rwa [b.at_port g,ne_eq,ink_zero]
  obtain ⟨x,ne,h,re⟩ := second_source g nz
  obtain ⟨j,rfl⟩ := b.find_port sphere g h
  have off : j ≠ i := fun e => ne (by rw [e])
  unfold z at h
  rw [b.at_port g,ne_eq,ink_zero] at h
  obtain ⟨u,t⟩ := thread_of_reachable g (H := support G z) (fun _ _ h => h.1) (0,1) re
  obtain ⟨v,w⟩ := thread_of_reachable g (H := Cap.inside G S)
    (fun _ _ e => e.1) (0,1) (b.across i j)
  have both := t.ends.add w.ends
  rw [show ∀ x : V → Ink, x + x = 0 from fun x => funext fun _ => ink_twice _] at both
  obtain ⟨q,e⟩ := FaceCut.integrate D sphere g both
  have keep (m : G.Dart) (out : ¬ (S m.fst ∧ S m.snd)) :
      q (left D m) + q (outer D m) = u m.edge := by
    have zero := (w.support m.fst m.snd).resolve_right (fun k => out k.2.1.2)
    exact (e m).trans (by rw [Pi.add_apply,zero,add_zero]; rfl)
  have eq (x y) (a : G.Adj x y) : u s(x,y) = zeroPatch D S q s(x,y) := by
    by_cases inS : S x ∧ S y
    · have stay : z s(x,y) = 0 := ite_eq_left inS
      rw [zeroPatch_read,ite_eq_left inS]
      exact (t.support x y).resolve_right (fun k => k.2.1.2 stay)
    let m : G.Dart := ⟨(x,y),a⟩
    exact (keep m inS).symm.trans (zeroPatch_off q m inS).symm
  refine ⟨j,off,h,q,?_,?_⟩
  · rintro _ _ ⟨_,m,out,rfl,rfl⟩ same
    have zero : z m.edge = 0 := (zeroPatch_off p m out).trans ((ink_zero _ _).mpr same)
    rw [← ink_zero,keep m out]
    exact (t.support _ _).resolve_right fun k => k.2.1.2 zero
  intro r
  rw [← b.at_port g]
  let m := d r
  obtain ⟨x,y,a,l,s,hx,hy⟩ := arms g m.adj
  rw [amount_at g m.adj a l s hx hy,← eq _ _ m.adj,← eq _ _ a,← eq _ _ l]
  exact t.ends _ _ _ _ m.adj a l s hx hy

include b sphere in
theorem divides (g : Geometry G) : Divides (Outside D S) (left D ∘ d) := by
  intro p a i turn
  let c (x) : Ink := (bit a (p x),0)
  have jump : c (left D (d i)) ≠ c (left D (d (i+1))) :=
    fun e => turn (congrArg Prod.fst e)
  obtain ⟨j,ne,t,q,flat,read⟩ := b.separate sphere g jump
  let r (x) := (q x).2 + (q (left D (d 0))).2
  refine ⟨j,ne,fun eq => t (congrArg (fun z : F2 => (z,(0:F2))) eq),r,?_,?_⟩
  · intro x y adj same
    exact congrArg (fun u : Ink => u.2 + (q (left D (d 0))).2)
      (flat adj (congrArg (fun z : F2 => (z,(0:F2))) same))
  have start : r (left D (d 0)) = 0 :=
    (show ∀ x : F2, x+x = 0 by decide +kernel) _
  apply toggle (b := r ∘ left D ∘ d) ne.symm start
  intro l
  have same (a b : Fin k) : (d a).fst = (d b).fst ↔ a = b :=
    ⟨fun e => ‹PortRing D S d›.one e,fun e => by rw [e]⟩
  have u := congrArg Prod.snd (read l)
  have test : ∀ x y : F2, x ≠ y ↔ x+y = 1 := by decide +kernel
  change (q (left D (d l))).2 + (q (left D (d (l+1)))).2 = _ at u
  simp only [Function.comp_apply,r,ne_eq,add_left_inj]
  rw [← ne_eq,test,u]
  by_cases a : l = i
  · subst l
    simp [pin,same,ne.symm]
  by_cases h : l = j
  · subst l
    simp [pin,same,ne]
  simp [pin,same,a,h]

end PortRing

end
end FourColor.Augment.Local.Port.Dual
