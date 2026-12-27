import MettapediaFourColor.LocalPortOddGain

/-!
# Changing a designated comparison on one side of a partition

Keep A fixed. A change at one edge outside its trace, allowing
other changes on a given list, is possible precisely when the
ends can be joined using the trace and the list. Other edges
between the complementary faces keep their actual differences.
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

def mesh (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj i j := (traceEdges D A).Adj i j ∨ G.Adj i j ∧ s(i,j) ∈ E
  symm := by
    constructor
    intro i j h
    exact h.imp Adj.symm (fun b => ⟨b.1.symm,by rw [Sym2.eq_swap]; exact b.2⟩)
  loopless := ⟨fun _ h => h.elim (fun t => t.ne rfl) (fun t => t.1.ne rfl)⟩

theorem mesh_sub (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V)) :
    mesh D A E ≤ G :=
  fun _ _ h => h.elim (fun t => sub D A t) And.left

def Tweak (D : Data G) (F : SimpleGraph V) (m : G.Dart) (k : Face D → F2) :=
  k (left D m) ≠ k (outer D m) ∧ ∀ l : G.Dart, ¬F.Adj l.fst l.snd →
    l.edge ≠ m.edge → k (left D l) = k (outer D l)

include sphere g in
theorem tweak_iff (le : F ≤ G) (r : ¬ F.Adj m.fst m.snd) :
    (∃ k, Tweak D F m k) ↔ F.Reachable m.fst m.snd := by
  constructor
  · rintro ⟨k,d,b⟩
    let p : Face D → Ink := fun i => (k i,0)
    apply (Phase.one_iff (show stepBit ≠ 0 by decide +kernel)).mp
    apply (Phase.completion g le (pulse_boundary g m.adj stepBit)).mp
    refine ⟨_,Dual.conservation D sphere g p,?_⟩
    intro i j ij off
    let l : G.Dart := ⟨(i,j),ij⟩
    rw [show s(i,j) = l.edge from rfl,Dual.diff_at]
    by_cases h : l.edge = s(m.fst,m.snd)
    · have diff := same_edge (p := fun i => (k i, (0 : F2)))
        (m := m) (fun e => d (congrArg Prod.fst e)) h
      rw [pulse,ite_eq_left h]
      exact (show ∀ x y : Ink, x ≠ y → x.2 = 0 → y.2 = 0 → x + y = stepBit
        by decide +kernel) _ _ diff rfl rfl
    rw [pulse,ite_eq_right h]
    exact (ink_zero _ _).mpr (Prod.ext (b l off h) rfl)
  intro w
  obtain ⟨f,s⟩ := thread_of_reachable g le stepBit w
  have h := (pulse_boundary g m.adj stepBit).add s.ends
  have twice : ∀ l : V → Ink, l + l = 0 := fun _ => funext fun _ => ink_twice _
  rw [twice] at h
  obtain ⟨p,readout⟩ := FaceCut.integrate D sphere g h
  have z (l : G.Dart) (off : ¬ F.Adj l.fst l.snd) : f s(l.fst,l.snd) = 0 :=
    (s.support _ _).resolve_right (fun a => off a.2.1)
  refine ⟨fun i => (p i).1,?_,?_⟩
  · have eq := readout m
    rw [Pi.add_apply,z m r,add_zero,pulse,ite_eq_left rfl] at eq
    exact (show ∀ x y : Ink, x + y = stepBit → x.1 ≠ y.1 by decide +kernel) _ _ eq
  intro l off ne
  have eq := readout l
  change s(l.fst,l.snd) ≠ s(m.fst,m.snd) at ne
  rw [Pi.add_apply,z l off,add_zero,pulse,ite_eq_right ne] at eq
  exact congrArg Prod.fst ((ink_zero _ _).mp eq)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
