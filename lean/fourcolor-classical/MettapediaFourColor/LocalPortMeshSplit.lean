import MettapediaFourColor.LocalPortMesh

/-!
# Prescribing every requested tip difference in one assignment

Contract the trace. When each requested edge separates after
removing itself, add the source-side cuts of the requested flips.
This argument keeps the identity of parallel edges.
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

def Splits (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V)) :=
  ∀ m : G.Dart, m.edge ∈ E →
    ¬(mesh D A (E.erase m.edge)).Reachable m.fst m.snd

def Uniform (F : SimpleGraph V) (r : V → F2) :=
  ∀ ⦃i j⦄, F.Adj i j → r i = r j

def Orient (D : Data G) (A : Face D → Prop) (E : Finset (Sym2 V))
    (d : Sym2 V → F2) :=
  ∃ r, Uniform (traceEdges D A) r ∧
    ∀ l : G.Dart, l.edge ∈ E → r l.fst + r l.snd = d l.edge

omit [Fintype V] [DecidableEq V] in
theorem uniform_along (h : Uniform F r) (w : F.Reachable i₀ j₀) :
    r i₀ = r j₀ := by
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => rfl
  | tail _ e ih => exact ih.trans (h e)

theorem one_split (sep : Splits D A E) (off : m.edge ∈ E) (d : F2) :
    Orient D A E (fun e => if e = m.edge then d else 0) := by
  let F := mesh D A (E.erase m.edge)
  let r : V → F2 := fun i => if F.Reachable m.fst i then d else 0
  have eq : Uniform F r := by
    intro i j h
    have e : F.Reachable m.fst i ↔ F.Reachable m.fst j :=
      ⟨fun w => w.trans h.reachable,fun w => w.trans h.symm.reachable⟩
    simp only [r,e]
  refine ⟨r,fun _ _ h => eq (.inl h),?_⟩
  intro l mem
  dsimp only
  split
  next e =>
    have u : r m.fst = d := ite_eq_left (.refl _)
    have v : r m.snd = 0 := ite_eq_right (sep m off)
    rcases (dart_edge_eq_iff l m).mp e with rfl|rfl
    · exact by rw [u,v,add_zero]
    change r m.snd + r m.fst = _
    rw [v,u,zero_add]
  next ne =>
    rw [eq (i := l.fst) (j := l.snd) (.inr ⟨l.adj,Finset.mem_erase.mpr ⟨ne,mem⟩⟩)]
    exact (show ∀ x : F2, x+x = 0 by decide +kernel) _

theorem orient_all (sep : Splits D A E) (d : Sym2 V → F2) :
    Orient D A E d := by
  have pick (e : Sym2 V) :
      Orient D A E (fun k => if k = e then d k else 0) := by
    by_cases h : ∃ m : G.Dart, m.edge ∈ E ∧ m.edge = e
    · obtain ⟨m,mem,rfl⟩ := h
      obtain ⟨r,u,b⟩ := one_split (m := m) sep mem (d m.edge)
      refine ⟨r,u,fun l hl => ?_⟩
      rw [b l hl]
      dsimp only
      split
      next h => rw [h]
      rfl
    refine ⟨fun _ => 0,fun _ _ _ => rfl,fun l mem => ?_⟩
    dsimp only
    rw [ite_eq_right (fun eq => h ⟨l,mem,eq⟩),zero_add]
  unfold Orient at pick
  choose x eq value using pick
  refine ⟨fun i => ∑ e ∈ E, x e i,fun i j h =>
    Finset.sum_congr rfl fun e _ => eq e h,?_⟩
  intro l mem
  rw [← Finset.sum_add_distrib]
  simp_rw [fun e => value e l mem]
  simp [mem]

theorem splits_iff : Splits D A E ↔ ∀ d, Orient D A E d := by
  refine ⟨orient_all,?_⟩
  intro h m mem w
  obtain ⟨r,unif,values⟩ := h (fun e => if e = m.edge then 1 else 0)
  have cond : Uniform (mesh D A (E.erase m.edge)) r := by
    rintro i j (e|⟨ij,h⟩)
    · exact unif e
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    have b := values ⟨(i,j),ij⟩ mem
    dsimp only at b
    rw [ite_eq_right (show (⟨(i,j),ij⟩ : G.Dart).edge ≠ m.edge from ne)] at b
    exact (show ∀ x y : F2, x+y = 0 → x = y by decide +kernel) _ _ b
  have eq := values m mem
  dsimp only at eq
  rw [ite_eq_left rfl,uniform_along cond w] at eq
  exact (show ∀ x : F2, x+x ≠ 1 by decide +kernel) _ eq


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
