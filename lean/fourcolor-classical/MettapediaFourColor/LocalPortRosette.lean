import MettapediaFourColor.LocalPortZone

/-!
# Recognizing the ten-port ring of five hexagons around a pentagon

Read the six neighbours of each petal in cyclic order. There are exactly
two successive exterior pairs on it, one on either side of the middle
position. Together they account for every outward dart.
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

namespace Crown

variable {x : Fin 5 → Face D} {z : Fin 10 → Face D}

def slots {W : Type} (u : W) (x : Fin 5 → W) (z : Fin 10 → W) (i : Fin 5) : Fin 6 → W :=
  ![x (i-1), u, x (i+1), z (middle i + 1), z (middle i), z (middle i - 1)]

def petals (u : Face D) (x : Fin 5 → Face D) (v : Face D) :=
  v = u ∨ ∃ i, v = x i

theorem away {v : Face D} : ¬petals u x v ↔ Far u x v := by
  simp only [petals,not_or,not_exists,Far,ne_eq]

structure Rosette (D : Data G) (u : Face D) (x : Fin 5 → Face D) (z : Fin 10 → Face D) : Prop where
  centre : ∀ i, x i ≠ u
  distinct : Function.Injective x
  far : ∀ j, Far u x (z j)
  separate : Function.Injective z
  touch : ∀ i, ∃ e : G.Dart, left D e = x i ∧ outer D e = u
  hub : ∀ e : G.Dart, left D e = u → ∃ i, outer D e = x i
  turn : ∀ i k, ∃ e : G.Dart, left D e = x i ∧ outer D e = slots u x z i k ∧
    outer D (advance D e) = slots u x z i (k+1)
  all : ∀ (i : Fin 5) (e : G.Dart), left D e = x i →
    ∃ k, outer D e = slots u x z i k ∧ outer D (advance D e) = slots u x z i (k+1)

namespace Rosette

variable (b : Rosette D u x z)
include b

theorem connected (v w : V) (s : zone D (petals u x) v) (t : zone D (petals u x) w) :
    (Cap.inside G (zone D (petals u x))).Reachable v w := by
  obtain ⟨r,_,h⟩ := b.touch 0
  have hub : petals u x u := .inl rfl
  suffices ∀ a, zone D (petals u x) a →
      (Cap.inside G (zone D (petals u x))).Reachable a r.symm.snd from
    (this v s).trans (this w t).symm
  rintro a ⟨e,rfl,l|⟨i,l⟩⟩
  · exact zone_path hub l h
  obtain ⟨f,p,q⟩ := b.touch i
  have mem : petals u x (x i) := .inr ⟨i,rfl⟩
  refine (zone_path mem l p).trans ((cross_edge ?_ ?_).trans (zone_path hub q h))
  · rwa [p]
  exact .inl q

theorem sectors (j : Fin 10) : sector D (petals u x) (z j) (z (j+1)) := by
  obtain ⟨i,rfl|rfl⟩ :=
    (show ∀ j : Fin 10, ∃ i, j = middle i ∨ j = middle i - 1 by decide +kernel) j
  · obtain ⟨e,s,p,q⟩ := b.turn i 3
    exact ⟨e,.inr ⟨i,s⟩,q,p⟩
  obtain ⟨e,s,p,q⟩ := b.turn i 4
  rw [sub_add_cancel]
  exact ⟨e,.inr ⟨i,s⟩,q,p⟩

theorem account (m : G.Dart) (s : petals u x (left D m))
    (p : ¬petals u x (outer D m)) (q : ¬petals u x (outer D (advance D m))) :
    ∃ j, outer D (advance D m) = z j ∧ outer D m = z (j+1) := by
  rcases s with s|⟨i,s⟩
  · exact (p (.inr (b.hub m s))).elim
  obtain ⟨k,l,r⟩ := b.all i m s
  fin_cases k
  · exact (p (.inr ⟨i-1,l⟩)).elim
  · exact (p (.inl l)).elim
  · exact (p (.inr ⟨i+1,l⟩)).elim
  · exact ⟨middle i,r,l⟩
  · exact ⟨middle i - 1,r,by rw [sub_add_cancel]; exact l⟩
  exact (q (.inr ⟨i-1,r⟩)).elim

theorem contact (e : G.Dart) (s : petals u x (left D e)) :
    Joins u x z (left D e) (outer D e) ∨ Joins u x z (outer D e) (left D e) := by
  rcases s with l|⟨i,l⟩
  · obtain ⟨i,h⟩ := b.hub e l
    exact .inr ⟨i,h,.inl l⟩
  obtain ⟨k,h,_⟩ := b.all i e l
  fin_cases k
  · exact .inr ⟨i-1,h,.inr (.inl (by rw [sub_add_cancel]; exact l))⟩
  · exact .inl ⟨i,l,.inl h⟩
  · exact .inl ⟨i,l,.inr (.inl h)⟩
  · exact .inl ⟨i,l,.inr (.inr (.inr (.inr h)))⟩
  · exact .inl ⟨i,l,.inr (.inr (.inr (.inl h)))⟩
  exact .inl ⟨i,l,.inr (.inr (.inl h))⟩

include sphere in
theorem frame (g : Geometry G)
    (simple : ∀ e f : G.Dart, left D e = left D f → outer D e = outer D f → e = f) :
    ∃ d : Fin 10 → G.Dart, Frame D (zone D (petals u x)) d u x ∧ left D ∘ d = z := by
  obtain ⟨d,r,h,c⟩ := zone_ring sphere g simple b.connected b.separate (by decide +kernel)
    (fun j => away.mpr (b.far j)) b.sectors b.account
  refine ⟨d,⟨r,b.centre,b.distinct,?_,fun _ l => away.mp (free_of_exit l).1⟩,h⟩
  intro e s t
  rw [h]
  by_cases a : petals u x (left D e)
  · exact b.contact e a
  exact (b.contact e.symm (Classical.byContradiction fun k => c e s t ⟨a,k⟩)).symm

end Rosette
end Crown

end
end FourColor.Augment.Local.Port.Dual
