import Mettapedia.Combinatorics.WitnessRigidity.InspectionLiftProjection

/-!
# An exact representation theorem for joint witness laws
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
  Mettapedia.Combinatorics.WitnessRigidity.ObservationLaw
open scoped Classical
open LocalCertificate
universe w
variable {W : Type w} [Fintype W] [DecidableEq W] {k : ℕ}
variable {X Y : Type*} [Fintype X] [Fintype Y]
variable {p : X → ℝ} {q : Y → ℝ} {f : X → W → Bool} {g : Y → W → Bool}
/-- A common auxiliary distribution may be sampled independently of the input.
The local verifier is shared by both populations. -/
def Represents (k n r : ℕ) (p : X → ℝ) (q : Y → ℝ) (f : X → W → Bool) (g : Y → W → Bool) :=
  ∃ (I R : Type w) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype R)
    (u : R → ℝ) (A : I → Type w)
    (a : X × R → ∀ i, A i) (b : Y × R → ∀ i, A i)
    (t : (∀ i, A i) → W → Finset I) (V : (∀ i, A i) → W → Prop),
    Law u ∧ Fintype.card I = n ∧ (∀ z j, (t z j).card = r) ∧
    (∀ x i, flags V (a (x,i)) = f x) ∧ (∀ y i, flags V (b (y,i)) = g y) ∧
    Deletions (tensor p u) (tensor q u) a b ∧ CompletionMoment.Local t (CompletionMoment.unit V) ∧
    ¬ CompletionMoment.Exposes (tensor p u) (tensor q u) a b t (CompletionMoment.unit V) k

omit [DecidableEq W] in
theorem necessary_law {n r : ℕ} (hp : Law p) (hq : Law q)
    (h : Represents k n r p q f g) : Small k p q f g := by
  obtain ⟨I,R,_,_,_,u,A,a,b,t,V,hu,_,_,ha,hb,hd,ht,hn⟩ := h
  classical
  exact (ignore p q hu (a := flags V ∘ a) (b := flags V ∘ b) ha hb).mp
    (required (tensor_law hp hu) (tensor_law hq hu) hd ht hn)

theorem representation (hp : Law p) (hq : Law q) (hk : k < Fintype.card W) :
    Small k p q f g ↔ Represents k ((Fintype.card W).choose k)
      ((Fintype.card W - 1).choose k) p q f g := by
  refine ⟨fun h => ?_,necessary_law hp hq⟩
  let L := small hk
  exact ⟨Facet W k,Tape L,inferInstance,inferInstance,inferInstance,
    noise L,fun _ => W → Bool,lifted L f,lifted L g,trace L,valid L,noise_law L,positions W k,
    fun _ a => width hk a,fun x r => truth L (f x) r,fun y r => truth L (g y) r,
    (small_iff hp hq hk).mpr h,replay L,no_cover hk p q f g⟩

end Mettapedia.Combinatorics.WitnessRigidity.InspectionLift
