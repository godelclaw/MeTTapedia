import MettapediaFourColor.LocalSupportDouble
import MettapediaFourColor.LocalEscortTarget

/-!
# Recovering both systems from one complete colouring
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence GoertzelV24FaceDualConnectedness
open GoertzelV24InducedHexCorridorTypes GoertzelV24TwoEdgeCutMinimality
open GoertzelV24BridgelessFaceTwoSided
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

attribute [local instance] Classical.propDecidable
open Region.Cut
variable {V : Type} {G F H M : SimpleGraph V} {S : V → Prop} {i j : V}

variable {x y : V} {z : Sym2 V → Ink}

def firstBit (z : Sym2 V → Ink) : Sym2 V → Ink := fun e => ((z e).1, 0)
def secondBit (z : Sym2 V → Ink) : Sym2 V → Ink := fun e => ((z e).2, 0)

theorem first_flow (b : Boundary G z 0) : Boundary G (firstBit z) 0 := by
  intro i j k l ij ik il jk jl kl
  apply Prod.ext
  · have eq := congrArg Prod.fst (b i j k l ij ik il jk jl kl)
    exact eq
  change (0 : F2) + (0 + 0) = 0
  simp

theorem second_flow (b : Boundary G z 0) : Boundary G (secondBit z) 0 :=
  first_flow (flip_boundary b)

theorem both_bits (z : Sym2 V → Ink) : firstBit z + flip (secondBit z) = z := by
  ext <;> simp [firstBit,secondBit,flip]

variable [Fintype V] [DecidableRel G.Adj]

/-- Every solution in the frame taking the mark to 11 is represented
by two binary systems. The reconstruction agrees on every edge. -/
theorem encode (g : Geometry G) (p : Partner G F H x y) (ok : Sound G z)
    (fr : z s(x, y) = (1, 1)) :
    ∃ d u, Joint G F H d u ∧ paint F H d u = z := by
  let w := duet F H + z
  have b : Boundary G w 0 := by
    simpa only [zero_add] using (duet_conserved g p.first p.second).add ok.1
  have onSite {i j} (f : F.Adj i j) (h : H.Adj i j) : w s(i, j) = (1, 1) := by
    unfold w
    rw [Pi.add_apply,(duet_zero ..).mpr ⟨f,h⟩,
      zero_add,(p.shared _ _).mp ⟨f,h⟩,fr]
  have binary (v : F2) : Bit (1, 0) (v, 0) :=
    (show ∀ v : F2, Bit (1, 0) (v, 0) by unfold Bit; decide +kernel) v
  refine ⟨firstBit w,secondBit w,⟨⟨first_flow b,fun _ _ _ => binary _,?_⟩,
    ⟨second_flow b,fun _ _ _ => binary _,?_⟩,?_⟩,?_⟩
  · intro i j f h
    simp [firstBit,onSite f h]
  · intro i j f h
    simp [secondBit,onSite f h]
  · intro i j e
    obtain ⟨f,h⟩ := not_or.mp (show ¬(F.Adj i j ∨ H.Adj i j) from e.2)
    simp only [firstBit,secondBit,w,Pi.add_apply,duet_read,ite_eq_right f,ite_eq_right h]
    exact (show ∀ v : Ink, v ≠ 0 →
       (((1, 1) + v).1, 0) = (0 : Ink) ∨ (((1, 1) + v).2, 0) = (0 : Ink)
       by decide +kernel) _ (ok.2 e.1)
  rw [paint,both_bits]
  change duet F H + (duet F H + z) = z
  have e : duet F H + duet F H = 0 := funext fun _ => ink_twice _
  rw [← add_assoc,e,zero_add]

theorem frame (g : Geometry G) (t : TaitColorable G) (x y : V) :
    ∃ z, Sound G z ∧ z s(x, y) = (1, 1) := by
  obtain ⟨A,B,a,b,n⟩ := two_of_tait g t
  have r {M N : SimpleGraph V} (l : Local.Full G M) (q : Local.Full G N)
      (w : ∀ i j, M.Adj i j → ¬N.Adj i j) (i : ¬M.Adj x y) (j : ¬N.Adj x y) :
      ∃ z, Sound G z ∧ z s(x, y) = (1, 1) := by
    refine ⟨duet M N,⟨duet_conserved g l q,?_⟩,by simp [duet_read,i,j]⟩
    intro v u _ zero
    obtain ⟨h,s⟩ := (duet_zero ..).mp zero
    exact w _ _ h s
  have c := Escort.third g a b n
  by_cases f : A.Adj x y
  · exact r b c (fun _ _ e h => h.2 (.inr e)) (n _ _ f) (fun h => h.2 (.inl f))
  by_cases h : B.Adj x y
  · exact r a c (fun _ _ e s => s.2 (.inl e)) f (fun s => s.2 (.inr h))
  exact r a b n f h

theorem pair_criterion (g : Geometry G) (p : Partner G F H x y) :
    TaitColorable G ↔ ∃ d u, Joint G F H d u ∧ ¬∃ i, Saturated F H (paint F H d u) i := by
  refine ⟨?_,fun ⟨_,_,a,b⟩ => a.finish g p.first p.second b⟩
  intro t
  obtain ⟨k,s,r⟩ := frame g t x y
  obtain ⟨d,u,jnt,eq⟩ := encode g p s r
  refine ⟨d,u,jnt,?_⟩
  rw [eq]
  rintro ⟨i,_,h⟩
  obtain ⟨a,b,_,e,m⟩ := h 0
  exact s.2 ((pair_thin g p.first p.second).sub e) m

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Support
