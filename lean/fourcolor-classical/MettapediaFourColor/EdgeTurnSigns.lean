import MettapediaFourColor.EdgeTurnLift

/-!
# Independent turn words that fit on their shared edges
-/
namespace FourColor.EdgeTurn
open SimpleGraph Finset Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceOrbitIncidence GoertzelV24StellarDualStructure EulerianSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem.{0, 0, 0} V E) (geo : Geometry R)

open SphericalTurns GoertzelV24FaceDualConnectedness

def sign (x : F2) : K := if x = 0 then 1 else -1

def Closes (x : R.D → F2) : Prop :=
  ∀ v, ∑ d ∈ R.dartsAt v, sign (x d) = 0

def Reads (b x : R.D → F2) : Prop :=
  Closes R x ∧ ∀ d, jumps R x d = b d

/-- Each vertex has its own reading up to reversing all the
signs. Only the single bit on the shared edge must agree. -/
def Local (b : R.D → F2) : Prop :=
  (∀ d, b (R.alpha d) = b d) ∧ ∀ v, ∃ p : R.D → F2,
    (∑ d ∈ R.dartsAt v, sign (p d)) = 0 ∧
    ∀ d, R.vertOf d = v → jumps R p d = b d

theorem read {b} (h : Local R b) : ∃ x, Reads R b x ∧ Agrees R x := by
  choose p zero atEdge using h.2
  let x := fun d => p (R.vertOf d) d
  have eq (d) : jumps R x d = b d := by
    conv_rhs => rw [← atEdge _ d rfl]
    simp only [jumps,x,R.vert_rho]
  refine ⟨x,⟨?_,eq⟩,fun d => by rw [eq,eq,h.1]⟩
  intro v
  refine Eq.trans (sum_congr rfl ?_) (zero v)
  intro d hd
  simp only [x,(mem_filter.mp hd).2]

theorem sign_add : ∀ a b, sign (a + b) = sign a * sign b := by decide +kernel

theorem sign_ne : ∀ a, sign a ≠ 0 := by decide +kernel

include geo in
theorem signing {b} (h : Local R b) :
    ∃ t : OrbitFace R → F2, Signing R (fun d => sign (t (dartOrbitFace R d))) ∧
      ∀ d, t (dartOrbitFace R d) + t (dartOrbitFace R (R.alpha d)) = b d := by
  obtain ⟨x,⟨close,agree⟩,ok⟩ := read R h
  obtain ⟨u,t,value⟩ := lift R geo ok
  refine ⟨t,⟨fun _ => sign_ne _,fun d => by rw [dartOrbitFace_phi_eq],?_⟩,?_⟩
  · intro v
    have eq (d) (hd : d ∈ R.dartsAt v) :
        sign (t (dartOrbitFace R d)) = sign (u v) * sign (x d) := by
      rw [← sign_add,value,(mem_filter.mp hd).2,← add_assoc,zmod2_add_self,zero_add]
    rw [sum_congr rfl eq,← mul_sum,close,mul_zero]
  intro d
  rw [← agree,jumps,value,value,R.vert_rho,across,add_add_add_comm,zmod2_add_self,zero_add]

include geo in
theorem assemble (simple : Function.Injective R.endpoints) {b} (h : Local R b) :
    ∃ (t : OrbitFace R → F2) (names : E → K) (shift : R.D → Color)
      (C : (rotationPrimalGraph R).Coloring Color),
      (∀ d, t (dartOrbitFace R d) + t (dartOrbitFace R (R.alpha d)) = b d) ∧
      (∀ d, names (R.edgeOf (R.phi d)) - names (R.edgeOf d) = sign (t (dartOrbitFace R d))) ∧
      ∀ d v, HeawoodAssembly.triangle R d v →
        C v = shift d + HeawoodAssembly.chart R names d v := by
  obtain ⟨t,h,v⟩ := signing R geo h
  obtain ⟨x,w,C,q,k⟩ := HeawoodAssembly.assemble R geo simple h
  exact ⟨t,x,w,C,v,q,k⟩

end
end FourColor.EdgeTurn
