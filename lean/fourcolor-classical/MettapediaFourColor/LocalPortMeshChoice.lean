import MettapediaFourColor.LocalPortMeshTips

/-!
# An alternative for a whole set of gaps

Close a nonempty subset of the specified gaps on one side,
or prescribe every opposite-tip parity on the other. In the
latter case the choice can be made without moving any gap.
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

def Missing (D : Data G) (p : Face D → Ink) (l : G.Dart) :=
  p (left D l) = p (outer D l)

def GapsOn (D : Data G) (A : Face D → Prop) (c : Face D → F2) (E : Finset (Sym2 V)) :=
  ∀ l : G.Dart, l.edge ∈ E →
    ¬(traceEdges D A).Adj l.fst l.snd ∧ c (left D l) = c (outer D l)

def Shrink (D : Data G) (E : Finset (Sym2 V)) (p q : Face D → Ink) :=
  (∃ l : G.Dart, l.edge ∈ E ∧ ¬Missing D q l) ∧
  ∀ l : G.Dart, l.edge ∉ E → (Missing D q l ↔ Missing D p l)

def PartialFix (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V))
    (a c : Face D → F2) :=
  ∃ b, Shrink D E (paint A a c) (paint A a b)

theorem erase_gap (h : GapsOn D A c E) (off : m.edge ∈ E) :
    ¬(mesh D A (E.erase m.edge)).Adj m.fst m.snd := by
  rintro (d|⟨_,d⟩)
  · exact (h m off).1 d
  exact (Finset.mem_erase.mp d).1 rfl

theorem shrink_iff (h : GapsOn D A c E) (a b : Face D → F2) :
    Shrink D E (paint A a c) (paint A a b) ↔
      ∃ m : G.Dart, m.edge ∈ E ∧ Tweak D (mesh D A (E.erase m.edge)) m (b+c) := by
  have cmp (i j x y : F2) : (i = j ↔ x = y) ↔ i+x = j+y := by
    revert i j x y
    decide +kernel
  constructor
  · rintro ⟨⟨m,mem,fixed⟩,free⟩
    obtain ⟨off,eq⟩ := h m mem
    obtain ⟨u,v⟩ := (outside m).mp off
    refine ⟨m,mem,?_,?_⟩
    · have diff : b (left D m) ≠ b (outer D m) := by simpa [Missing,paint,u,v] using fixed
      simp only [Pi.add_apply,eq]
      exact fun e => diff (add_right_cancel e)
    intro l d ne
    have old := free l (fun hit => d (.inr ⟨l.adj,Finset.mem_erase.mpr ⟨ne,hit⟩⟩))
    obtain ⟨x,y⟩ := (outside l).mp (fun t => d (.inl t))
    apply (cmp _ _ _ _).mp
    simpa [Missing,paint,x,y] using old
  rintro ⟨m,mem,d,eq⟩
  obtain ⟨off,s⟩ := h m mem
  obtain ⟨u,v⟩ := (outside m).mp off
  constructor
  · refine ⟨m,mem,fun z => d ?_⟩
    exact (cmp _ _ _ _).mp (iff_of_true (by simpa [Missing,paint,u,v] using z) s)
  intro l ne
  by_cases out : ¬ (traceEdges D A).Adj l.fst l.snd
  · have old := eq l (fun t => t.elim out fun e => ne (Finset.mem_erase.mp e.2).2)
      (fun t => ne (t.symm ▸ mem))
    obtain ⟨x,y⟩ := (outside l).mp out
    simpa [Missing,paint,x,y] using
      (cmp (b (left D l)) (b (outer D l)) (c (left D l)) (c (outer D l))).mpr old
  rw [outside] at out
  by_cases x : A (left D l) <;> by_cases y : A (outer D l) <;>
    simp_all only [Missing,paint,↓reduceIte,Prod.mk.injEq,not_true_eq_false,not_false_eq_true,
      true_and,one_ne_zero,zero_ne_one,and_false]

include sphere g in
theorem partial_iff (h : GapsOn D A c E) (a : Face D → F2) :
    PartialFix D A E a c ↔ ¬Splits D A E := by
  constructor
  · rintro ⟨b,w⟩ sep
    obtain ⟨m,mem,t⟩ := (shrink_iff h a b).mp w
    exact sep m mem ((tweak_iff sphere g (mesh_sub D A _) (erase_gap h mem)).mp ⟨_,t⟩)
  intro no
  unfold Splits at no
  push Not at no
  obtain ⟨m,mem,w⟩ := no
  obtain ⟨k,t⟩ := (tweak_iff sphere g (mesh_sub D A _) (erase_gap h mem)).mpr w
  refine ⟨k+c,(shrink_iff h _ _).mpr ⟨m,mem,?_⟩⟩
  have eq : k+c+c = k := by
    funext i
    exact (show ∀ x y : F2, x+y+y = x by decide +kernel) _ _
  rw [eq]
  exact t

include sphere g in
theorem alternative (h : GapsOn D A c E) (s : points D A E) (a : Face D → F2) :
    (¬PartialFix D A E a c) ↔ ∀ d, ChooseTips D A E a d := by
  rw [partial_iff sphere g h,not_not,independent_iff sphere g s]


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
