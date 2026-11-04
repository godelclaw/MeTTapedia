import MettapediaFourColor.FanHoleSite

/-!
# One step of the joint fan-filling induction

An indexed independent set is chosen geometrically. Removing any one site
transports every remaining site and its full parity contribution. The
single joint equation, including shared boundary vertices, is preserved.
-/

namespace FourColor.FanHoleBatch

open Mettapedia.GraphTheory.FourColor
open GoertzelV24FaceDualConnectedness EulerianSphere FanHoleSite
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V E I : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (R : RotationSystem V E) (sites : I → Site R)

def Independent : Prop := Pairwise fun i j =>
  (sites i).hub ≠ (sites j).hub ∧ ¬ (rotationPrimalGraph R).Adj (sites i).hub (sites j).hub

variable {R}

def Kept : Set V := {v | ∀ i, v ≠ (sites i).hub}

abbrev Remaining (a : I) := {i : I // i ≠ a}

def remaining (geometry : Geometry R) (independent : Independent R sites) (a : I)
    (i : Remaining a) : Site ((sites a).fill geometry) :=
  (sites a).transport (sites i.val) geometry
    (independent i.property).1 (independent i.property.symm).2

theorem remaining_hub (geometry : Geometry R) (independent : Independent R sites)
    (a : I) (i : Remaining a) :
    (remaining sites geometry independent a i).hub =
      (⟨(sites i.val).hub,(independent i.property).1⟩ : (sites a).Vertex) :=
  Site.transport_hub _ _ _ _ _

theorem remaining_independent (geometry : Geometry R) (independent : Independent R sites)
    (a : I) : Independent ((sites a).fill geometry) (remaining sites geometry independent a) := by
  intro i j different
  have distinct : i.val ≠ j.val := fun same => different (Subtype.ext same)
  constructor
  · intro same
    rw [remaining_hub,remaining_hub] at same
    exact (independent distinct).1 (congrArg Subtype.val same)
  · exact Site.transport_separated _ _ _ _ _ _ _ _ (independent distinct).2

theorem remaining_kept (geometry : Geometry R) (independent : Independent R sites)
    (a : I) (v : (sites a).Vertex) :
    v ∈ Kept (remaining sites geometry independent a) ↔ v.val ∈ Kept sites := by
  constructor
  · intro kept i
    by_cases same : i = a
    · subst i
      exact v.property
    · intro hit
      apply kept ⟨i,same⟩
      rw [remaining_hub]
      exact Subtype.ext hit
  · intro kept i same
    rw [remaining_hub] at same
    exact kept i.val (congrArg Subtype.val same)

theorem remaining_contribution (geometry : Geometry R) (independent : Independent R sites)
    (a : I) (i : Remaining a) (v : (sites a).Vertex) :
    (remaining sites geometry independent a i).contribution v = (sites i.val).contribution v.val :=
  Site.transport_contribution _ _ _ _ _ _

variable [Fintype I] [DecidableEq I]

/-- Exact splitting of the indexed sum; no cost is discarded at a shared vertex. -/
theorem sum_split (f : I → ℕ) (a : I) :
    f a + ∑ i : Remaining a, f i.val = ∑ i : I, f i := by
  letI : Fintype {i : I // i = a} := Subtype.fintype (fun i : I => i = a)
  have partition := Fintype.sum_subtype_add_sum_subtype (fun i : I => i = a) f
  have single : (∑ i : {i : I // i = a}, f i.val) = f a :=
    Fintype.sum_subsingleton (fun i : {i : I // i = a} => f i.val) ⟨a,rfl⟩
  have same := Subsingleton.elim (Subtype.fintype (fun i : I => ¬ i = a))
    (inferInstance : Fintype (Remaining a))
  rw [same] at partition
  change (∑ i : {i : I // i = a}, f i.val) +
    (∑ i : Remaining a, f i.val) = ∑ i : I, f i at partition
  rw [single] at partition
  exact partition

def Cancel : Prop := ∀ v ∈ Kept sites, (degree R v + ∑ i : I, (sites i).contribution v) % 2 = 0

theorem remaining_cancel (geometry : Geometry R) (independent : Independent R sites)
    (cancel : Cancel sites) (a : I) : Cancel (remaining sites geometry independent a) := by
  intro v kept
  have old := cancel v.val ((remaining_kept sites geometry independent a v).mp kept)
  have degree := (sites a).parity geometry v
  have sums : (∑ i : Remaining a, (remaining sites geometry independent a i).contribution v) =
      ∑ i : Remaining a, (sites i.val).contribution v.val := by
    apply Finset.sum_congr rfl
    intro i _
    exact remaining_contribution sites geometry independent a i v
  have split := sum_split (fun i => (sites i).contribution v.val) a
  rw [sums]
  omega

end
end FourColor.FanHoleBatch
