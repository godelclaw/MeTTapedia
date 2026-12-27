import MettapediaFourColor.LocalPortMeshRead

/-!
# Exact independent control of opposite tips

Each directed edge has one third face at its head. Read the
two tips in either order. The requested value is their final
difference, so it is independent of the order used to name them.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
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
  {d : Fin 6 → G.Dart} {i j : Fin 6} (g : Geometry G)

open Layer.Bend LowFaces
open Phase.Region.Splice Phase.Region.Splice.Barrier
variable {v : Fin 8 ↪ V} (b : Joined G (around D) v)
  {x y z : Face D}

variable {r : V → F2} {W : Finset V}

variable {S A : Face D → Prop} {a c k : Face D → F2}


variable {F H : SimpleGraph V} {i₀ j₀ u₀ v₀ : V}

variable {E T : Finset (Sym2 V)}

def tipAt (D : Data G) (l : G.Dart) : Face D := outer D (advance D l)

def tips (D : Data G) (a : Face D → F2) (l : G.Dart) :=
  a (tipAt D l) + a (tipAt D l.symm)

def points (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V)) :=
  ∀ l : G.Dart, l.edge ∈ E → A (tipAt D l)

def ChooseTips (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V))
    (a : Face D → F2) (d : Sym2 V → F2) :=
  ∃ k, SameShift D A k ∧ ∀ l : G.Dart, l.edge ∈ E → tips D (a+k) l = d l.edge

def prior (D : Data G) (a : Face D → F2) (e : Sym2 V) : F2 :=
  if h : ∃ l : G.Dart, l.edge = e then tips D a h.choose else 0

theorem prior_at (D : Data G) (a : Face D → F2) (m : G.Dart) :
    prior D a m.edge = tips D a m := by
  have h : ∃ l : G.Dart, l.edge = m.edge := ⟨m,rfl⟩
  rw [prior,dite_eq_left h]
  rcases (dart_edge_eq_iff _ _).mp h.choose_spec with e|e
  · rw [e]
  rw [e]
  exact add_comm _ _

theorem read_tip (h : ReadsShift D A k r) (u : A (tipAt D m)) :
    k (tipAt D m) = r m.snd := by
  have t := h (advance D m).symm u
  exact t.trans (congrArg r (Dual.ends m).1)

theorem read_tips (h : ReadsShift D A k r) (s : points D A E) (off : m.edge ∈ E)
    (a : Face D → F2) :
    tips D (a+k) m = prior D a m.edge + (r m.fst + r m.snd) := by
  rw [prior_at,tips,tips,Pi.add_apply,Pi.add_apply,
    read_tip h (s m off),read_tip h (s m.symm (by simpa using off)),add_add_add_comm,
    add_comm (r m.snd)]
  rfl

include sphere g in
theorem tips_iff (s : points D A E) (a : Face D → F2) (d : Sym2 V → F2) :
    ChooseTips D A E a d ↔ Orient D A E (prior D a + d) := by
  have cancel : ∀ i j z : F2, i+j = z ↔ j = i+z := by decide +kernel
  constructor
  · rintro ⟨k,same,fits⟩
    obtain ⟨r,h,u⟩ := from_faces sphere g same
    refine ⟨r,u,fun l mem => ?_⟩
    apply (cancel _ _ _).mp
    rw [← read_tips (m := l) h s mem a,fits l mem]
  rintro ⟨r,u,eq⟩
  obtain ⟨k,h,same⟩ := on_trace u
  refine ⟨k,same,fun l mem => ?_⟩
  rw [read_tips (m := l) h s mem a]
  exact (cancel _ _ _).mpr (eq l mem)

include sphere g in
theorem independent_iff (s : points D A E) (a : Face D → F2) :
    (∀ d, ChooseTips D A E a d) ↔ Splits D A E := by
  simp_rw [tips_iff sphere g s,splits_iff]
  constructor
  · intro h d
    have eq : prior D a + (prior D a + d) = d := by
      funext i
      exact (show ∀ x y : F2, x+(x+y) = y by decide +kernel) _ _
    exact eq ▸ h (prior D a + d)
  exact fun h d => h _


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
