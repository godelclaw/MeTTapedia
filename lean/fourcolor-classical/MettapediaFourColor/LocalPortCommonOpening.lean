import MettapediaFourColor.LocalPortFaceClass

/-!
# Keeping an opening through a change in one colour pair

At a given opening, the centre may use any colour absent from the
other spokes. A change confined to one pair preserves the availability
of both untouched colours. If neither is available, both choices
must be in the changed pair. In either case one fixed edge colour
can be retained throughout the exchanges at this opening.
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

variable {k : ℕ} [NeZero k] {d : Fin k → G.Dart} {a : Ink} {i j : Fin k}

namespace Cycle

abbrev OneLayer (w v : Word k) (a : Ink) (t : F2) :=
  ∀ l, v l = w l ∨ (bit a (w l) = t ∧ v l = w l + a)

omit [NeZero k] in
theorem compatible {w v : Word k} {t : F2} (step : OneLayer w v a t)
    (start : freeAt w i) (finish : freeAt v i) :
    ∃ b c : Ink, bit a b = bit a c ∧
      ∀ l, l ≠ i → b ≠ w l ∧ c ≠ v l := by
  obtain ⟨b,hb⟩ := start
  obtain ⟨c,hc⟩ := finish
  by_cases b₀ : bit a b = t
  · by_cases c₀ : bit a c = t
    · exact ⟨b,c,b₀.trans c₀.symm,fun l ne => ⟨hb l ne,hc l ne⟩⟩
    refine ⟨c,c,rfl,fun l ne => ⟨?_,hc l ne⟩⟩
    intro eq
    rcases step l with h|h
    · exact hc l ne (eq.trans h.symm)
    exact c₀ (eq.symm ▸ h.1)
  refine ⟨b,b,rfl,fun l ne => ⟨hb l ne,?_⟩⟩
  intro eq
  rcases step l with h|h
  · exact hb l ne (eq.trans h)
  apply b₀
  rw [eq,h.2,← h.1]
  exact (show ∀ x y : Ink, bit x (y+x) = bit x y by decide +kernel) _ _

theorem guard_of_free (c : Cycle D u d) {t : F2} (nz : a ≠ 0)
    (step : OneLayer (word D d p) (word D d q) a t)
    (start : freeAt (word D d p) i) (finish : freeAt (word D d q) i) :
    ∃ b e, Guard (rim D u) (fun l : G.Dart => p (outer D l))
      (fun l : G.Dart => q (outer D l)) a (d i) b e := by
  obtain ⟨b,e,s,v⟩ := compatible step start finish
  refine ⟨b,e,?_⟩
  intro l mem ne
  obtain ⟨j,rfl⟩ := c.onto l mem
  obtain ⟨x,y⟩ := v j fun eq => ne (congrArg d eq)
  refine ⟨x,y,?_⟩
  have same : bit a (word D d q j) = bit a (word D d p j) := by
    rcases step j with z|z
    · rw [z]
    rw [z.2]
    exact (show ∀ u v : Ink, bit u (v+u) = bit u v by decide +kernel) _ _
  have law : ∀ a b x : Ink, a ≠ 0 → b ≠ x → (b+x = a ↔ bit a b = bit a x) := by
    decide +kernel
  exact (law a _ _ nz x).trans ((by rw [s,same] :
    bit a b = bit a (word D d p j) ↔ bit a e = bit a (word D d q j)).trans
      (law a _ _ nz y).symm)

include sphere in
theorem lift_pair (g : Geometry G) (c : Cycle D u d) {t : F2}
    (ok : Vertex.Proper (disk D u) p) (ok' : Vertex.Proper (disk D u) q)
    (nz : a ≠ 0) (step : OneLayer (word D d p) (word D d q) a t)
    (same : ∀ ⦃x y⦄, (disk D u).Adj x y → (p x + p y = a ↔ q x + q y = a))
    (start : freeAt (word D d p) i) (finish : freeAt (word D d q) i) :
    ∃ f h, Model D u p (d i) f ∧ Model D u q (d i) h ∧
      FixedWalk G (d i).fst (d i).snd a f h := by
  obtain ⟨b,e,h⟩ := guard_of_free c nz step start finish
  have k := centre_ok (m := d i) (b := b) ok (fun l mem ne => (h l mem ne).1)
  have l := centre_ok (m := d i) (b := e) ok' (fun l mem ne => (h l mem ne).2.1)
  obtain ⟨o,v⟩ := project D sphere g (d i).adj k
  obtain ⟨o',v'⟩ := project D sphere g (d i).adj l
  exact ⟨_,_,⟨c.mem i,o,_,v,centre_off _ _ _⟩,⟨c.mem i,o',_,v',centre_off _ _ _⟩,
    all_choices g o o' nz ((support_iff sphere o o' v v').mpr (centre_support h same))⟩

end Cycle

end
end FourColor.Augment.Local.Port.Dual
