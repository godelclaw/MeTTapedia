import Mettapedia.Combinatorics.WitnessRigidity.CommitmentTests

/-!
# A second characterization using arbitrary prescribed supports
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Commitment
open Finset JointTest TreeTransport UniformTransport ForestTransport RationalTransport
open scoped Classical
variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
variable {p : X → ℝ} {q : Y → ℝ} {f : I → X ⊕ Y → X ⊕ Y}
def Covers (I : Type*) (T : (X → ℝ) → (Y → ℝ) → Prop) : Prop :=
  ∀ p q (π : I → X × Y → ℝ), Law p → Law q → (∀ i, Joint p q (π i)) →
    ∃ r s, ∃ ρ : I → X × Y → ℝ, Law r ∧ Law s ∧ T r s ∧
      ∀ i, Joint r s (ρ i) ∧ Uses (π i) (ρ i)

variable [Nonempty I]

theorem reduce_edges (hp : Law p) (π : I → X × Y → ℝ) (hj : ∀ i, Joint p q (π i)) :
    ∃ r s, ∃ ρ : I → X × Y → ℝ, Law r ∧ Law s ∧ Pinned I r s ∧ Uses p r ∧ Uses q s ∧
      ∀ i, Joint r s (ρ i) ∧ Uses (π i) (ρ i) := by
  let u (z : I × X × Y) := π z.1 z.2
  have hu : Plans u (RationalTransport.pair p q) := plans hp hj
  obtain ⟨v,z,hv,hs,hk,_⟩ := RationalTransport.reduce hu 0 0
  exact ⟨_,_,slice v,hv.laws.1,hv.laws.2,pinned hv hk,smaller_fst hu hv hs,smaller_snd hu hv hs,
    fun i => ⟨hv.joint i,fun e => hs (i,e)⟩⟩

theorem covers_iff (T : (X → ℝ) → (Y → ℝ) → Prop) :
    Covers I T ↔ RationalTransport.Complete I T := by
  constructor
  · intro ht
    apply (categorical_iff T).mpr
    intro f p q hp hq he
    choose π hj ha using fun i => (ObservationLaw.equal_iff hp.nn hq.nn).mp (he i)
    obtain ⟨r,s,ρ,hr,hs,hk,hρ⟩ := ht p q π hp hq hj
    refine ⟨r,s,hr,hs,hk,fun i => ObservationLaw.agree_equal (hρ i).1 ?_⟩
    intro x y hh
    apply ha i
    exact ((hj i).nn (x,y)).lt_of_ne (fun h => hh.ne' ((hρ i).2 (x,y) h.symm))
  intro ht p q π hp _ hj
  obtain ⟨r,s,ρ,hr,hs,hk,_,_,hρ⟩ := reduce_edges hp π hj
  exact ⟨r,s,ρ,hr,hs,(complete_iff T).mp ht _ _ hr hs hk,hρ⟩

end Mettapedia.Combinatorics.WitnessRigidity.Commitment
