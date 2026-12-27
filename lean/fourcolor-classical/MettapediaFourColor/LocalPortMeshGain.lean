import MettapediaFourColor.LocalPortMeshControl

/-!
# Consequence for residual gain

Failure requires an irreducible nonempty set on every perfect
matching. Even then every simultaneous port pattern occurs there
in a single field, with no possible completion in one further phase.
At a supplied partner, keep the exact original mark.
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

include g in
omit [DecidableEq V] in
theorem sound_gain (s : Narrow G r W) (w : Phase.Sound G h) : ∃ q, Better G r q := by
  obtain ⟨l,_,u,o⟩ := w.ready g (show stepBit ≠ 0 by decide +kernel)
    (show unitBit ≠ 0 by decide +kernel) (show stepBit ≠ unitBit by decide +kernel)
  exact gain_of_tait g s (duet_finish g l u o)

def Tries (D : Data G) (F : SimpleGraph V) (f : Sym2 V → Ink) :=
  ∀ d : Sym2 V → F2, ∃ h, Phase.Layer G stepBit f h ∧ Pattern D h d ∧
    HoldsMatching (G := G) F h ∧ (∀ l : G.Dart, h l.edge = 0 ↔ f l.edge = 0) ∧
    (∀ l : G.Dart, F.Adj l.fst l.snd → h l.edge = f l.edge) ∧
    ∀ b : Ink, b ≠ 0 → ¬Phase.Balanced (tracks G h b) (amount G (Phase.holes b h))

include g in
theorem full_control (s : Narrow G r W) (stall : ¬∃ q, Better G r q)
    (support : HoldsMatching (G := G) F f) (c : Control D f) : Tries D F f := by
  intro d
  obtain ⟨h,layer,pattern,hold,diff⟩ := c d
  refine ⟨h,layer,pattern,(supported_phase support layer.1).mp layer,hold,
    fun l mem => diff l ((support l).mpr mem),?_⟩
  intro b nz clear
  obtain ⟨_,path⟩ := (Phase.route_holes g).mpr clear
  exact stall (gain_of_tait g s (Phase.colour g layer.1 nz path))

include sphere g in
theorem necessary_mesh (s : Narrow G r W) (stall : ¬∃ q, Better G r q)
    (m : Local.Full G F) :
    ∃ k, Boundary G k 0 ∧ HoldsMatching (G := G) F k ∧ StableZeros G k ∧
      (∃ l : G.Dart, k l.edge = 0) ∧ Tries D F k := by
  obtain ⟨k,z,p,u,c⟩ := every_matching sphere g m
  refine ⟨k,z,p,u,?_,full_control g s stall p c⟩
  by_contra! no
  exact stall (sound_gain g s (show Phase.Sound G k from
    ⟨z,fun i j e => no ⟨(i,j),e⟩⟩))

include sphere g in
theorem partner_mesh (s : Narrow G r W) (stall : ¬∃ q, Better G r q)
    (pair : Partner G F H m.fst m.snd) :
    ∃ k, Phase.Layer G stepBit (duet F H) k ∧ Single G m.fst m.snd k ∧
      StableZeros G k ∧ Tries D H k := by
  have keep : HoldsMatching (G := G) H (duet F H) := by
    intro l
    rw [show l.edge = s(l.fst,l.snd) from rfl,duet_read]
    split <;> split <;> simp_all only [Phase.Bit,stepBit,Prod.mk.injEq,Prod.zero_eq_mk,
      one_ne_zero,zero_ne_one,and_true,and_false,false_or,true_or]
  obtain ⟨k,layer,supp,sub,u,c⟩ := reduce_field sphere g pair.second
    (duet_conserved g pair.first pair.second) keep
  refine ⟨k,layer,⟨pair.edge,?_,layer.1⟩,u,full_control g s stall supp c⟩
  intro i j e
  constructor
  · intro z
    exact (pair.shared i j).mp ((duet_zero _ _ _ _).mp (sub ⟨(i,j),e⟩ z))
  intro eq
  by_contra no
  apply stall
  apply sound_gain g s (h := k)
  refine ⟨layer.1,fun v w adj zero => ?_⟩
  have hit := (pair.shared v w).mp ((duet_zero _ _ _ _).mp (sub ⟨(v,w),adj⟩ zero))
  exact no (by rw [eq,← hit]; exact zero)


end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction
