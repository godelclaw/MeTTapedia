import MettapediaFourColor.TwoTipOuterDisk
import MettapediaFourColor.ShortOuterLobe

/-!
# Collisions in the two-tip boundary walk consume actual star intervals

At an ordinary position the rotation passes two deleted rim neighbours.
At an extra position it passes one. Two distinct positions at the same
vertex must fit both intervals in its degree-five or degree-six star.
The bounds force a shared exterior dart. If the inward darts are
distinct, they are consecutive in the original rotation and give a
one-turn closing corner on that arc of the boundary.
-/
namespace FourColor.TwoTipOuterRuns

open SimpleGraph Equiv Equiv.Perm Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ShortOuterLobe
open TwoTipOuterIncidence (circuit incidentBefore incidentAfter slot kIndex tip extraAt)
open TwoTipOuterDisk (forward toAfter toBefore keep retained)

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

local notation "P" => circuit N
local notation "F" => forward N
local notation "K" => keep N
local notation "r" => N.rotation.vertexRotation

def ordinary (i : Fin 12) : Prop := (slot (kIndex N) i).isLeft = true

def gap (i : Fin 12) : ℕ := (slot (kIndex N) i).elim (fun _ => 3) (fun _ => 2)

def backward (i : Fin 12) : G.Dart :=
  InducedSphericalRotation.dartEmbedding G K (TwoTipOuterDisk.border N i)

local notation "B" => backward N
local notation "g" => gap N

theorem degree (i : Fin 12) : G.degree (P i) = 5 ∨ G.degree (P i) = 6 :=
  N.profile _ ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) _).mp (retained N i)).1

theorem away (i : Fin 12) {v : V} (edge : G.Adj (P i) v) : v ≠ N.d.fst := by
  rintro rfl
  obtain ⟨j,atJ⟩ := WheelNeighborhood.covers N.rotation N.d N.sphere.cyclic N.arity edge.symm
  exact ((FiveRimOuterReturns.mem_keep N.rotation N.d (n := 5) _).mp (retained N i)).2 j atJ.symm

theorem gap_domain (i : Fin 12) : g i = 2 ∨ g i = 3 := by
  cases hs : slot (kIndex N) i <;> simp [gap,hs]

theorem ordinary_iff (i : Fin 12) : ordinary N i ↔ g i = 3 := by
  cases hs : slot (kIndex N) i <;> simp [ordinary,gap,hs]

private theorem after_rotation (i : Fin 12) :
    (r ^ (g i - 1)) (F i) = toBefore N i := by
  rcases TwoTipOuterDisk.middle_turn N i with same | next
  · have back : g i = 2 := by
      cases hs : slot (kIndex N) i with
      | inr b => simp [gap,hs]
      | inl j =>
        have targets := congrArg (fun d : G.Dart => d.snd) same
        change TwoTipHatChordSupply.rim N (incidentAfter N i) =
          TwoTipHatChordSupply.rim N (incidentBefore N i) at targets
        have read := WheelNeighborhood.neighbor_injective N.rotation N.d N.sphere.cyclic
          N.arity (by decide : 0 < 10) targets
        simp only [incidentAfter,incidentBefore,hs,Sum.elim_inl,id_eq] at read
        exact ((by decide +kernel : ∀ u : Fin 10, u + 1 ≠ u) j read).elim
    rw [back,show 2 - 1 = 1 by decide,pow_one,TwoTipOuterDisk.first_turn,same]
  · have back : g i = 3 := by
      cases hs : slot (kIndex N) i with
      | inl j => simp [gap,hs]
      | inr b =>
        have same : toAfter N i = toBefore N i := by
          apply Dart.ext
          change (P i,TwoTipHatChordSupply.rim N (incidentAfter N i)) =
            (P i,TwoTipHatChordSupply.rim N (incidentBefore N i))
          simp only [incidentAfter,incidentBefore,hs,Sum.elim_inr]
        have fixed : r (F i) = r (r (F i)) := by
          rw [TwoTipOuterDisk.first_turn,next,← same]
        have start := N.rotation.vertexRotation.injective fixed
        have hits := congrArg (fun d : G.Dart => d.snd)
          (start.trans (TwoTipOuterDisk.first_turn N i))
        change P (i + 1) = (toAfter N i).snd at hits
        exact (FiveRimOuterReturns.rim_deleted N.rotation N.d _ (hits ▸ retained N (i + 1))).elim
    rw [back,show 3 - 1 = 2 by decide,pow_two,Perm.mul_apply,TwoTipOuterDisk.first_turn,next]

theorem traverse (i : Fin 12) : (r ^ g i) (F i) = B i := by
  obtain two | three := gap_domain N i
  all_goals have count : g i = (g i - 1) + 1 := by omega
  all_goals calc
    (r ^ g i) (F i) = r ((r ^ (g i - 1)) (F i)) := by
      nth_rw 1 [count]
      rw [pow_succ',Perm.mul_apply]
    _ = B i := by rw [after_rotation]; exact TwoTipOuterDisk.last_turn N i

theorem turns (i : Fin 12) : Turn N.rotation (g i) (P i) (P (i + 1)) (P (i - 1)) :=
  ⟨(F i).adj,(B i).adj,traverse N i⟩

theorem ordinary_turn (i : Fin 12) (regular : ordinary N i) :
    Turn N.rotation 3 (P i) (P (i + 1)) (P (i - 1)) :=
  (ordinary_iff N i).mp regular ▸ turns N i

private theorem removed_between (i : Fin 12) (m : ℕ) (positive : 0 < m) (small : m < g i) :
    ((r ^ m) (F i)).snd ∉ K := by
  by_cases one : m = 1
  · rw [one,pow_one,TwoTipOuterDisk.first_turn]
    exact FiveRimOuterReturns.rim_deleted N.rotation N.d _
  · have count : m = g i - 1 := by rcases gap_domain N i with h | h <;> omega
    rw [count,after_rotation]
    exact FiveRimOuterReturns.rim_deleted N.rotation N.d _

private def contactIndices (t : Fin 10) : Fin 10 ⊕ Bool → Fin 10 × Fin 10
  | .inl j => (j,j + 1)
  | .inr b => let j := if b then t else 0; (j,j)

private theorem contact_injective (k : Fin 5) :
    Function.Injective (fun i => contactIndices ⟨2*k.val + 1,by omega⟩ (slot k i)) := by
  have check : ∀ j : Fin 5, ∀ i a : Fin 12,
      contactIndices ⟨2*j.val + 1,by omega⟩ (slot j i) =
        contactIndices ⟨2*j.val + 1,by omega⟩ (slot j a) → i = a := by decide +kernel
  exact check k

private theorem indices (i : Fin 12) :
    contactIndices (tip N) (slot (kIndex N) i) = (incidentBefore N i,incidentAfter N i) := by
  cases hs : slot (kIndex N) i <;> simp [contactIndices,incidentBefore,incidentAfter,hs]

theorem forward_injective : Function.Injective F := by
  intro a b same
  have apart (i j : Fin 12) (eq : F i = F j) : g i ≤ g j := by
    by_contra! h
    have pos : 0 < g j := by rcases gap_domain N j with h | h <;> omega
    have lost := removed_between N i (g j) pos h
    rw [eq,traverse] at lost
    exact lost (retained N (j - 1))
  have equal := Nat.le_antisymm (apart a b same) (apart b a same.symm)
  have first := congrArg (fun x => r x) same
  rw [TwoTipOuterDisk.first_turn,TwoTipOuterDisk.first_turn] at first
  have last := congrArg (fun x => (r ^ (g a - 1)) x) same
  rw [after_rotation,show g a - 1 = g b - 1 by rw [equal],after_rotation] at last
  have injective := WheelNeighborhood.neighbor_injective N.rotation N.d N.sphere.cyclic
    N.arity (by decide : 0 < 10)
  apply contact_injective (kIndex N)
  change contactIndices (tip N) (slot (kIndex N) a) =
    contactIndices (tip N) (slot (kIndex N) b)
  rw [indices,indices,Prod.mk.injEq]
  have leftAt := congrArg (fun d : G.Dart => d.snd) last
  have rightAt := congrArg (fun d : G.Dart => d.snd) first
  exact ⟨injective leftAt,injective rightAt⟩

theorem no_return_two (i : Fin 12) : P (i + 1) ≠ P (i - 1) := by
  intro same
  have darts : F i = B i := by
    apply Dart.ext
    exact Prod.ext rfl same
  have bound := degree N i
  have small := gap_domain N i
  have samePoint : RotationStarArc.point N.rotation (F i) (g i) =
      RotationStarArc.point N.rotation (F i) 0 :=
    congrArg (fun d : G.Dart => d.snd) ((traverse N i).trans darts.symm)
  have equal := RotationStarArc.point_injective N.rotation (F i) N.sphere.cyclic
    (by change g i < G.degree (P i); omega)
    (by change 0 < G.degree (P i); omega) samePoint
  omega

private theorem some_ordinary (a b : Fin 12) (unequal : a ≠ b) (collision : P a = P b)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : ordinary N a ∨ ordinary N b := by
  cases ha : slot (kIndex N) a with
  | inl i => exact Or.inl (by simp [ordinary,ha])
  | inr i =>
    cases hb : slot (kIndex N) b with
    | inl j => exact Or.inr (by simp [ordinary,hb])
    | inr j =>
      have different : i ≠ j := by
        rintro rfl
        apply unequal
        apply contact_injective (kIndex N)
        simp only [ha,hb]
      change TwoTipOuterIncidence.label N (slot (kIndex N) a) =
        TwoTipOuterIncidence.label N (slot (kIndex N) b) at collision
      cases i <;> cases j <;> simp_all [TwoTipOuterIncidence.label,eq_comm]

set_option maxHeartbeats 600000 in
-- The first-return intervals carry subtypes from the induced graph.
theorem closing_corner (a b : Fin 12) (unequal : a ≠ b) (collision : P a = P b)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) (inner : P (a + 1) ≠ P (b - 1)) :
    P (a - 1) = P (b + 1) ∧ ¬ (ordinary N a ↔ ordinary N b) ∧
      Turn N.rotation 1 (P a) (P (b - 1)) (P (a + 1)) := by
  let d := G.degree (P a)
  have range : d = 5 ∨ d = 6 := degree N a
  obtain ⟨n,lt,step⟩ := FacialStarCompletion.covers N.rotation N.sphere.cyclic
    (F a) (F b) collision.symm
  change n < d at lt
  have back : (r ^ (d - n)) (F b) = F a := by
    rw [← step,← Perm.mul_apply,← pow_add,Nat.sub_add_cancel lt.le]
    exact FacialStarCompletion.pow_degree N.rotation N.sphere.cyclic (F a)
  have pos : 0 < n := by
    by_contra! h
    have zero : n = 0 := by omega
    rw [zero,pow_zero,Perm.one_apply] at step
    exact unequal (forward_injective N step)
  have least : g a ≤ n := by
    by_contra! h
    have lost := removed_between N a n pos h
    rw [step] at lost
    exact lost (retained N (b + 1))
  have other : g b < d - n := by
    by_contra! h
    by_cases equal : g b = d - n
    · rw [← equal,traverse] at back
      exact inner (congrArg (fun e : G.Dart => e.snd) back.symm)
    · have lost := removed_between N b (d - n) (by omega) (by omega)
      rw [back] at lost
      exact lost (retained N (a + 1))
  have sizes : (g a = 2 ∧ g b = 3) ∨ (g a = 3 ∧ g b = 2) := by
    have pick := (some_ordinary N a b unequal collision distinct).imp
      ((ordinary_iff N a).mp) ((ordinary_iff N b).mp)
    rcases gap_domain N a with first | first <;> rcases gap_domain N b with last | last
    all_goals omega
  have exactFirst : n = g a := by omega
  have exactLast : d - n = g b + 1 := by omega
  rw [exactFirst,traverse] at step
  rw [exactLast,pow_succ',Perm.mul_apply,traverse] at back
  refine ⟨congrArg (fun e : G.Dart => e.snd) step,?_,?_⟩
  · rw [ordinary_iff,ordinary_iff]
    rcases sizes with sizes | sizes <;> omega
  · have edge : G.Adj (P a) (P (b - 1)) := collision.symm ▸ (B b).adj
    have same : (⟨(P a,P (b - 1)),edge⟩ : G.Dart) = B b := by
      apply Dart.ext
      exact Prod.ext collision rfl
    exact ⟨edge,(F a).adj,by rw [pow_one,same]; exact back⟩

end
end FourColor.TwoTipOuterRuns
