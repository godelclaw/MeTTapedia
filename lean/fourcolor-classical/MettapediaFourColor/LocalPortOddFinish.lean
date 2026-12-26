import MettapediaFourColor.LocalPortOddRequests
import MettapediaFourColor.LocalPortPhaseParity

/-!
# Which choices can finish?

Keep the original mark in the first round and open exactly the
selected edges. In a successful second round all the gaps receive
the same colour. Its colour class must be a perfect matching with
even complementary circuits. The converse constructs both rounds.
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

variable {b₀ : Ink}

def Success (G : SimpleGraph V) (f : Sym2 V → Ink) (t b₀ : Ink) (E : Finset (Sym2 V)) :=
  ∃ h w, Requests G f t E h ∧ Phase.Layer G b₀ h w ∧ Phase.Sound G w

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
theorem success_exact :
    Success G f t b₀ E ↔ Phase.Realise G f t b₀ (fun e => f e = 0 ∨ e ∈ E) := by
  constructor
  · rintro ⟨h,w,⟨l,d⟩,s,z⟩
    exact ⟨h,w,l,s,z,fun _ _ ij => d ⟨(_, _),ij⟩⟩
  rintro ⟨h,w,l,s,z,d⟩
  exact ⟨h,w,⟨l,fun i => d i.adj⟩,s,z⟩

theorem parity_order (nb : b₀ ≠ 0) :
    Phase.Balanced F (fun _ => b₀) ↔ EvenParts F := by
  rw [Phase.balance_order nb]
  unfold EvenParts
  apply forall_congr'
  intro i
  apply iff_of_eq
  congr 2
  ext j
  simp

include g in
theorem success_iff (s : Single G m.fst m.snd f) (nz : t ≠ 0) (nb : b₀ ≠ 0)
    (d : t ≠ b₀) (names : ∀ e ∈ E, f e = t) :
    Success G f t b₀ E ↔ ∃ M, Local.Full G M ∧ M.Adj m.fst m.snd ∧
      EvenParts (G \ M) ∧
      ∀ l : G.Dart, l.edge ∈ E ↔ f l.edge = t ∧ M.Adj l.fst l.snd := by
  rw [success_exact,Phase.realise_iff g s.sum nz nb d]
  have zero : f m.edge = 0 := (s.zero _ _ m.adj).mpr rfl
  constructor
  · rintro ⟨M,ok,h⟩
    refine ⟨M,ok.1,((h m.adj).mp (.inl zero)).2,
      (parity_order nb).mp ((Phase.even_complement g ok.1 nz nb d).mp ok),?_⟩
    intro l
    refine ⟨fun i => ⟨names _ i,((h l.adj).mp (.inr i)).2⟩,?_⟩
    rintro ⟨i,u⟩
    exact ((h l.adj).mpr ⟨.inr i,u⟩).resolve_left (i.trans_ne nz)
  rintro ⟨M,a,c,v,h⟩
  refine ⟨M,(Phase.even_complement g a nz nb d).mpr ((parity_order nb).mpr v),?_⟩
  intro i j ij
  have he : s(i,j) ∈ E ↔ f s(i,j) = t ∧ M.Adj i j := h ⟨(i,j),ij⟩
  by_cases z : f s(i,j) = 0
  · have member : M.Adj i j := by
      change s(i,j) ∈ M.edgeSet
      rw [(s.zero i j ij).mp z]
      exact c
    exact iff_of_true (.inl z) ⟨.inl z,member⟩
  simpa only [Phase.Bit,or_iff_right z] using he

include g in
omit [DecidableEq V] in
theorem Success.gain (h : Success G f t b₀ E) (nz : t ≠ 0) (nb : b₀ ≠ 0)
    (d : t ≠ b₀) (s : Narrow G r W) : ∃ q, Better G r q := by
  obtain ⟨_,_,_,_,z⟩ := h
  obtain ⟨a,_,b,w⟩ := z.ready g nz nb d
  exact gain_of_tait g s (duet_finish g a b w)

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
