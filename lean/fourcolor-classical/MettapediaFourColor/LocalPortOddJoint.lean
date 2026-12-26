import MettapediaFourColor.LocalPortOddSwitch

/-!
# Simultaneous changes without disjointness assumptions

Add the closed fields. An edge hit twice cancels, even when two
chosen routes coincide for a long stretch. On restricted edges the
two requests have disjoint support, so each request survives.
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

variable {t : Ink} {E U : Finset (Sym2 V)}


def chords (G : SimpleGraph V) (f : Sym2 V → Ink) (t : Ink) :=
  (Finset.univ.filter fun n : G.Dart =>
    f n.edge = t ∧ (tracks G f t).Reachable n.fst n.snd).image (·.edge)

omit [DecidableRel G.Adj] in
theorem chord_mem {e : Sym2 V} :
    e ∈ chords G f t ↔ ∃ n : G.Dart, f n.edge = t ∧
      (tracks G f t).Reachable n.fst n.snd ∧ n.edge = e := by
  simp only [chords,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,and_assoc]

omit [Fintype V] [DecidableRel G.Adj] in
theorem Switch.insert {e : Sym2 V} {w : Sym2 V → Ink}
    (l : Switch G f t {e} h) (s : Switch G f t E w) (fresh : e ∉ E) :
    Switch G f t (insert e E) (h+w) := by
  refine ⟨by simpa only [zero_add] using l.closed.add s.closed,
    fun j => (l.bits j).add (s.bits j),?_⟩
  intro j bit
  rw [Pi.add_apply,l.exactOn j bit,s.exactOn j bit]
  by_cases eq : j.edge = e
  · simp [eq,fresh]
  simp [eq]

include g in
theorem switch_all (nz : t ≠ 0) (sub : E ⊆ chords G f t) :
    ∃ h, Switch G f t E h := by
  induction E using Finset.induction_on with
  | empty =>
    refine ⟨0,fun _ _ _ _ _ _ _ _ _ _ => ?_,fun _ => .inl rfl,fun _ _ => ?_⟩ <;> simp
  | @insert e E fresh ih =>
    obtain ⟨s,w⟩ := ih (fun _ q => sub (Finset.mem_insert_of_mem q))
    obtain ⟨n,_,path,rfl⟩ := chord_mem.mp (sub (Finset.mem_insert_self e E))
    obtain ⟨k,l⟩ := (switch_iff g n nz).mpr path
    exact ⟨k+s,l.insert w fresh⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem Switch.layer (z : Boundary G f 0) (s : Switch G f t E h) :
    Phase.Layer G t f (f+h) := by
  refine ⟨by simpa only [zero_add] using z.add s.closed,?_⟩
  intro i j ij
  rw [Pi.add_apply,← add_assoc,ink_twice,zero_add]
  exact s.bits ⟨(i,j),ij⟩

omit [DecidableRel G.Adj] in
theorem Switch.zeros (sub : E ⊆ chords G f t) (s : Switch G f t E h)
    (l : G.Dart) :
    (f+h) l.edge = 0 ↔ f l.edge = 0 ∨ l.edge ∈ E := by
  rw [Pi.add_apply,ink_zero]
  have forced (x : l.edge ∈ E) : f l.edge = t := by
    obtain ⟨n,name,_,eq⟩ := chord_mem.mp (sub x)
    exact eq ▸ name
  by_cases x : l.edge ∈ E
  · rw [s.exactOn l (.inr (forced x)),ite_eq_left x]
    exact iff_of_true (forced x) (.inr x)
  rw [or_iff_left x]
  constructor
  · intro eq
    exact eq.trans ((s.exactOn l (eq.symm ▸ s.bits l)).trans (ite_eq_right x))
  intro z
  exact z.trans ((s.exactOn l (.inl z)).trans (ite_eq_right x)).symm

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
