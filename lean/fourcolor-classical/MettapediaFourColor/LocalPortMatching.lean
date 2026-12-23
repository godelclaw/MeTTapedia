import MettapediaFourColor.LocalPortHeptagon
import MettapediaFourColor.LocalPortNormalize

/-!
# Transport into matching pairs

Under permanent failure every accessible mark admits a locked matching
pair on the very same trajectory. Normalize the two pairs of arms and
then fix one actual matching while naming the other colours. No fresh
colouring witness at the destination is assumed.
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

variable {z : Station G}

/-- A tour can change faces and reverse the reading of a mark. -/
def Sealed (D : Data G) (z : Station G) :=
  ∀ n : G.Dart, ∀ h, Roam D z (n,h) → Single G n.fst n.snd h

theorem Sealed.locked (lock : Sealed D z) (r : Roam D z (m, f)) :
    Locked G m.fst m.snd f :=
  fun _ w => lock _ _ (r.tail (.around (along w)))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem second_track {F H : SimpleGraph V} {x y : V} (s : Partner G F H x y) :
    inkPair G (duet F H) (1,0) = H := by
  ext i j
  change G.Adj i j ∧ (_ ∨ _) ↔ _
  rw [duet_read]
  by_cases k : H.Adj i j
  · rw [ite_eq_left k]
    split <;> simp [k,s.second.sub k]
  rw [ite_eq_right k]
  simp [Prod.ext_iff,k]

omit [DecidableEq V] in
theorem name_pair (g : Geometry G) {a : Ink} (e : EqualArms G m.fst m.snd f a) :
    ∃ F H, Partner G F H m.fst m.snd ∧ Walk G m.fst m.snd f (duet F H) := by
  by_cases ne : (0,1) ≠ a
  · obtain ⟨b,hb,ab,nb⟩ :=
      (show ∀ x : Ink, ∃ b : Ink, b ≠ 0 ∧ b ≠ x ∧ ((0,1) : Ink) ≠ b by decide +kernel) a
    have s := e.partner g (by decide : ((0,1) : Ink) ≠ 0) ne hb ab nb
    exact ⟨_,_,s,(all_choices g (entry e.toSingle) (entry (s.flow g).toSingle)
      (by decide : ((0,1) : Ink) ≠ 0) s.first_track.symm).walk⟩
  have eq := not_not.mp ne
  subst a
  have s := e.partner (b := (1,1)) (c := (1,0)) g
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_,_,s,(all_choices g (entry e.toSingle) (entry (s.flow g).toSingle)
    (by decide : ((1,0) : Ink) ≠ 0) (second_track s).symm).walk⟩

theorem Sealed.pair (g : Geometry G) (lock : Sealed D z) (hit : Hit D z m) :
    ∃ F H, Partner G F H m.fst m.snd ∧ Roam D z (m,duet F H) ∧
      Locked G m.fst m.snd (duet F H) := by
  obtain ⟨t,r⟩ := hit
  obtain ⟨h,a,v,e,_⟩ := (lock.locked r).normalize g
  have path : Walk G m.fst m.snd t h := by
    rcases v with rfl|v
    · exact .refl
    exact .single v
  obtain ⟨F,H,b,d⟩ := name_pair (m := m) g e
  have k : Roam D z (m,duet F H) := r.tail (.around (along (path.trans d)))
  exact ⟨F,H,b,k,lock.locked k⟩

theorem finish_of_not_sealed (g : Geometry G) (s : Valid z) (e : ¬Sealed D z) :
    TaitColorable G := by
  unfold Sealed at e
  push Not at e
  obtain ⟨m,h,w,r⟩ := e
  have o : Opened G m.fst m.snd h := travel_valid s w
  exact o.colour g (mt (o.stalled g).mp r)

/- If no larger face is accessible, each prescribed mark on a
pentagon sharing an edge with a pentagon is accessible. -/
include sphere in
theorem pentagon_target (g : Geometry G) (s : Valid z)
    (short : ∀ i, Reached D z i → Short D i)
    (size : (rim D (left D m)).card = 5)
    (neighboring : ∃ n : G.Dart, left D n = left D m ∧ (rim D (outer D n)).card = 5) :
    Hit D z m := by
  obtain ⟨n,h,b⟩ := neighboring
  have reached : Reached D z (left D m) := by
    by_contra v
    rw [← h] at v
    have eq := (surround sphere g s short v).2.1
    omega
  by_contra t
  have eq := (spread sphere g s reached (short _ reached) rfl t).1
  omega

include sphere in
theorem Sealed.target (g : Geometry G) (s : Valid z) (lock : Sealed D z)
    (short : ∀ i, Reached D z i → Short D i)
    (size : (rim D (left D m)).card = 5)
    (neighboring : ∃ n : G.Dart, left D n = left D m ∧ (rim D (outer D n)).card = 5) :
    ∃ F H, Partner G F H m.fst m.snd ∧ Roam D z (m,duet F H) ∧
      Locked G m.fst m.snd (duet F H) :=
  Sealed.pair g lock (pentagon_target sphere g s short size neighboring)

end
end FourColor.Augment.Local.Port.Dual
