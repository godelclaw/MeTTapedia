import MettapediaFourColor.StraightPoleLeafDeficit
import MettapediaFourColor.StraightPolePairedMap

/-!
# Transport the deficit along an injective face reading
-/
namespace FourColor.Augment.Local.Straight.Surround
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalOverlap EvenWheelBoundaryReading
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

variable [Fintype W] (geo : WheelGeometricDomain.Data R) {v w p q r : W}

open Port.Height.Flood

attribute [local instance] Classical.propDecidable

variable {a b z t : W}

variable {c u : W}


open Port.Wheel Parallel Ternary

open Port.Dual.Moment Fin.NatCast

open EndCount

namespace LeafPay

variable {U : Type} {K : SimpleGraph U} [K.LocallyFinite] (f : K →g G)
  (inj : Function.Injective f) (deg : ∀ a, K.degree a = G.degree (f a))

include deg in
omit [Fintype W] in
theorem credit_map (p : U) : credit G (f p) ≤ credit K p := by
  by_cases clean : Clean G (f p)
  · have other : Clean K p := by
      intro x px
      rw [deg]
      exact clean _ (f.map_adj px)
    have push : Triangle K p → Triangle G (f p) := by
      rintro ⟨x,y,px,py,xy,dx,dy⟩
      exact ⟨_,_,f.map_adj px,f.map_adj py,f.map_adj xy,(deg x).symm.trans dx,(deg y).symm.trans dy⟩
    simp only [credit,clean,other,↓reduceIte]
    split <;> split <;> first | decide | solve_by_elim
  simp [credit,clean]

include inj deg in
theorem shortage_map [Fintype U] (conn : G.Connected) (budget : shortage G) :
    shortage K := by
  classical
  by_cases empty : Fives K = ∅
  · simp [shortage,missed,triangles,empty]
  obtain ⟨x,_⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  have onto := Incidence.onto_of_vertex f inj deg conn x
  have lows : (Fives K).image f = Fives G := by
    ext a
    obtain ⟨b,rfl⟩ := onto a
    simp [Fives,Finset.mem_image,inj.eq_iff,deg]
  have highs : (LargeFaces K).image f = LargeFaces G := by
    ext a
    obtain ⟨b,rfl⟩ := onto a
    simp [LargeFaces,Finset.mem_image,inj.eq_iff,deg]
  have seven : sevenCount K = sevenCount G := by
    have e : ((LargeFaces K).filter (fun a => K.degree a = 7)).image f =
        (LargeFaces G).filter (fun a => G.degree a = 7) := by
      ext a
      obtain ⟨b,rfl⟩ := onto a
      simp [LargeFaces,Finset.mem_image,inj.eq_iff,deg]
    rw [sevenCount,sevenCount,← e,Finset.card_image_of_injective _ inj]
  have high : above G = above K := by
    rw [above,above,← highs,← seven,Finset.card_image_of_injective _ inj,
      tallExtras,tallExtras,← highs,Finset.sum_image (fun _ _ _ _ e => inj e)]
    simp only [deg]
  have eq := lost G
  rw [← lows,Finset.card_image_of_injective _ inj,Finset.sum_image (fun _ _ _ _ e => inj e)] at eq
  have bill := Finset.sum_le_sum (s := Fives K) fun p _ => credit_map f deg p
  have final := lost K
  unfold shortage at *
  omega

end LeafPay

end
end FourColor.Augment.Local.Straight.Surround
