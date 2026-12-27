import Mettapedia.Computability.PNP.PNPv13JointExact
import Mettapedia.Combinatorics.WitnessRigidity.FairCubeBlocks

/-!
# Prefix extension by the value of one previously unread coordinate
-/

noncomputable section
namespace Mettapedia.Computability.PNP.V13Joint

open Finset Mettapedia.Combinatorics.WitnessRigidity.JointTest
open Mettapedia.Combinatorics.WitnessRigidity.RectangleLaw
open scoped Classical
set_option autoImplicit false

attribute [local instance] V13QuantitativeEnsemble.worldFintype
variable {E : V13QuantitativeEnsemble} {θ : E.Parameter} {m t : ℕ} {j : E.TargetCoord θ m t}

open Mettapedia.Combinatorics.WitnessRigidity

variable {b : ℝ} {coherent : Prop}
variable {Y₀ Y₁ : E.Public θ m t} {u v : E.Prefix θ m t} {r : E.Probe θ m t}
variable {S C : E.World θ m t → E.World θ m t → Prop}
variable {J : Finset (E.GaugeCoord θ m t)} {γ : E.gaugeAssignment J}
variable {d : Bool} {Y : E.Public θ m t}
variable {Γ : V13FiniteCoupling (E.World θ m t)} {i : E.GaugeCoord θ m t}

def ReadsBits (E : V13QuantitativeEnsemble) (θ : E.Parameter) (m t : ℕ) :=
  ∀ (u : E.Prefix θ m t) i, i ∉ E.gaugeSupport u → ∀ b : Bool, ∃ v : E.Prefix θ m t,
    (∀ k, k ∈ E.gaugeSupport v → k ∈ E.gaugeSupport u ∨ k = i) ∧
    ∀ z, E.prefixConsistent v z ↔ E.prefixConsistent u z ∧ E.gaugeValue z i = b

theorem ReadsBits.many (h : ReadsBits E θ m t)
    (hu : ∀ i, i ∈ J → i ∉ E.gaugeSupport u) (f : E.GaugeCoord θ m t → Bool) :
    ∃ v : E.Prefix θ m t,
      (∀ k, k ∈ E.gaugeSupport v → k ∈ E.gaugeSupport u ∨ k ∈ J) ∧
      ∀ z, E.prefixConsistent v z ↔ E.prefixConsistent u z ∧
        ∀ i, i ∈ J → E.gaugeValue z i = f i := by
  induction J using Finset.induction_on with
  | empty => exact ⟨u,fun _ hk => Or.inl hk,by simp⟩
  | @insert i J hi ih =>
    obtain ⟨v,hv,he⟩ := ih (fun k hk => hu k (mem_insert_of_mem hk))
    have hn : i ∉ E.gaugeSupport v := fun hh =>
      hi ((hv i hh).resolve_left (hu i (mem_insert_self _ _)))
    obtain ⟨w,hw,hf⟩ := h v i hn (f i)
    refine ⟨w,fun k hk => ?_,fun z => ?_⟩
    · rcases hw k hk with h|rfl
      · exact (hv k h).imp_right mem_insert_of_mem
      exact Or.inr (mem_insert_self _ _)
    · rw [hf,he,forall_mem_insert]
      tauto

theorem ReadsBits.except (h : ReadsBits E θ m t)
    (hu : ∀ i, i ∈ J → i ∉ E.gaugeSupport u) (k : J) (a : J → Bool) :
    ∃ v : E.Prefix θ m t, k.val ∉ E.gaugeSupport v ∧
      ∀ z, E.publicPrefixCondition Y v z ↔ E.publicPrefixCondition Y u z ∧
        ∀ i : J, i ≠ k → E.gaugeValue z i.val = a i := by
  let f (i : E.GaugeCoord θ m t) := if hi : i ∈ J then a ⟨i,hi⟩ else false
  obtain ⟨v,hv,he⟩ := h.many (J := J.erase k.val) (u := u)
    (fun i hi => hu i (mem_of_mem_erase hi)) f
  refine ⟨v,fun hh => notMem_erase _ _ ((hv _ hh).resolve_left (hu _ k.property)),?_⟩
  intro z
  simp only [V13QuantitativeEnsemble.publicPrefixCondition,he,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro ht i hi
    have hh := ht i.val (mem_erase.mpr ⟨fun h => hi (Subtype.ext h),i.property⟩)
    simpa [f] using hh
  intro ht i hi
  obtain ⟨hn,hm⟩ := mem_erase.mp hi
  simpa [f,hm] using ht ⟨i,hm⟩ (fun he => hn (congrArg Subtype.val he))


end Mettapedia.Computability.PNP.V13Joint
