import MettapediaFourColor.LocalSignJunction

/-!
# Two local continuations of a ternary switch
-/
namespace FourColor.Augment.Local.Sign
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

open GoertzelV24TwoDefectParity Port Port.Vertex.Tally.Triad
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (g : Geometry G) {A : Chart G} {f : Sym2 V → Trit} {i j k : V}

def Copy (G : SimpleGraph V) (f y : Sym2 V → Trit) (i : V) :=
  ∃ t, ∀ j, G.Adj i j → y s(i,j) = f s(i,j) + t

def Constant (G : SimpleGraph V) (y : Sym2 V → Trit) (i : V) :=
  ∃ t, ∀ j, G.Adj i j → y s(i,j) = t

variable {y : Sym2 V → Trit}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem delta (p : Balanced G f) (s : Balanced G y) : Balanced G (y - f) := by
  intro v a b c va vb vc ab ac bc
  simp only [Pi.sub_apply]
  rw [sub_add_sub_comm,sub_add_sub_comm,s v a b c va vb vc ab ac bc,
    p v a b c va vb vc ab ac bc,sub_self]

omit [DecidableEq V] in
include g in
/-- At every ordinary vertex the increment is either constant or the
old assignment plus a constant. One incoming value fixes the constant. -/
theorem wire (p : Balanced G f) (s : Balanced G y) :
    Pivot (A.row f) (A.row y) ↔ ∀ i, A.row f i ≠ 0 → Constant G y i ∨ Copy G f y i := by
  constructor
  · intro h i out
    rcases h i out with same|same
    · exact .inl ⟨_,fun j ij => flat g s same ij⟩
    have low : A.row (y - f) i = 0 := by
      rw [Chart.row,Pi.sub_apply,Pi.sub_apply,sub_sub_sub_comm]
      exact sub_eq_zero.mpr same
    right
    refine ⟨(y-f) s(i, A.a i),fun j ij => ?_⟩
    exact (sub_eq_iff_eq_add'.mp (flat g (delta p s) low ij))
  intro law i out
  rcases law i out with ⟨u,h⟩|⟨u,h⟩
  · left
    rw [Chart.row,h _ (A.right _),h _ (A.left _),sub_self]
  right
  rw [Chart.row,h _ (A.right _),h _ (A.left _),add_sub_add_right_eq_sub]
  rfl

end
end FourColor.Augment.Local.Sign
