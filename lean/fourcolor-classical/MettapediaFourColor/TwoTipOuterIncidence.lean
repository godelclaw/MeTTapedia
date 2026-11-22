import MettapediaFourColor.TwoTipHatChordSupply
import MettapediaFourColor.TwoTipRepeatedExtraCut

/-!
# Exact incidences of the twelve positions outside a two-tip rim

Without a hub four-cycle, ordinary outer positions have precisely their
two prescribed rim contacts and cannot coincide. The two distinct extras
have just their respective tips as contacts. The literal outer circuit
has twelve distinct vertices, with a corner supplied at every step.
-/
namespace FourColor.TwoTipOuterIncidence

open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalOverlap ExceptionalCoreOrientation
open TwoTipHatChordSupply (rim boundary NoFour)
open Fin.NatCast Fin.CommRing

noncomputable section
attribute [local instance] Classical.propDecidable
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (N : TwoTipFourRecognition.Form G)

abbrev tip := TwoTipFourIndices.tip N.k N.bound
abbrev extraAt (i : Fin 10) := MixedRimStars.extra N.rotation N.d N.sphere.cyclic N.arity
  (TwoTipFourRecognition.triangular N) i

private theorem port_eq : ∀ i j : Fin 10, (i = j ∨ i = j + 1) →
    (i + 1 = j ∨ i + 1 = j + 1) → i = j := by decide +kernel

theorem boundary_injective (noFour : NoFour N) : Function.Injective (boundary N) := by
  intro i j same
  have pair := TwoTipHatChordSupply.contact_pair N i
  rw [same] at pair
  exact port_eq i j
    (TwoTipHatChordSupply.exact_contacts N noFour j i pair.1)
    (TwoTipHatChordSupply.exact_contacts N noFour j (i+1) pair.2)

theorem five (i : Fin 10) (notFirst : i ≠ 0) (notSecond : i ≠ tip N) :
    G.degree (rim N i) = 5 := by
  obtain ⟨q,atI⟩ := TwoTipFourIndices.slot_covers N.k N.bound i notFirst notSecond
  rw [← atI]
  exact (G.degree_instance_independent _ _ _).trans (N.active_five q)

theorem first_six : G.degree (rim N 0) = 6 :=
  (G.degree_instance_independent _ _ _).trans N.first_six

theorem second_six : G.degree (rim N (tip N)) = 6 :=
  (G.degree_instance_independent _ _ _).trans N.second_six

theorem tip_nonzero : tip N ≠ 0 := by
  intro same
  have value := congrArg Fin.val same
  change 2 * N.k + 1 = 0 at value
  omega

theorem extra_ne_boundary (noFour : NoFour N) (t : Fin 10) (six : G.degree (rim N t) = 6)
    (i : Fin 10) : extraAt N t ≠ boundary N i := by
  intro same
  have edge : G.Adj (boundary N i) (rim N t) :=
    same ▸ (MixedRimStars.six_left N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) t).2.1.symm
  have injective := WheelNeighborhood.neighbor_injective N.rotation
    (EvenWheelBoundaryReading.base N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) t) N.sphere.cyclic
    (show G.degree (rim N t) = 6 from six) (by decide)
  rcases TwoTipHatChordSupply.exact_contacts N noFour i t edge with here | next
  · subst i
    rw [boundary,MixedRimStars.six_value _ _ _ _ _ _ six] at same
    have indices : (4 : Fin 6) = 5 := injective same
    contradiction
  · have before : i = t - 1 := by rw [next,add_sub_cancel_right]
    rw [before,boundary,← MixedRimStars.three N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) t] at same
    have indices : (4 : Fin 6) = 3 := injective same
    contradiction

theorem extra_edges (noFour : NoFour N)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) (second : Bool) (i : Fin 10) :
    G.Adj (extraAt N (if second then tip N else 0)) (rim N i) ↔
      i = (if second then tip N else 0) := by
  let t := if second then tip N else 0
  have six : G.degree (rim N t) = 6 := by
    cases second
    · exact first_six N
    · exact second_six N
  have apart (j : Fin 10) : extraAt N t ≠ rim N j :=
    MixedRimStars.extra_ne_rim N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) N.chordless t j six
  have noHub : extraAt N t ≠ N.d.fst :=
    MixedRimStars.extra_ne_hub N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) t six
  change G.Adj (extraAt N t) (rim N i) ↔ i = t
  constructor
  · intro edge
    have fiveCase (five : G.degree (rim N i) = 5) : False := by
      rcases MixedRimStars.five_neighbours N.rotation N.d N.sphere.cyclic N.arity
          (TwoTipFourRecognition.triangular N) i five _ edge.symm with
        next | core | previous | left | right
      · exact apart _ next
      · exact noHub core
      · exact apart _ previous
      · exact extra_ne_boundary N noFour t six _ left
      · exact extra_ne_boundary N noFour t six _ right
    have sixCase (other : G.degree (rim N i) = 6) (notSame : extraAt N t ≠ extraAt N i) :
        False := by
      rcases MixedRimStars.six_neighbours N.rotation N.d N.sphere.cyclic N.arity
          (TwoTipFourRecognition.triangular N) i other _ edge.symm with
        next | core | previous | left | middle | right
      · exact apart _ next
      · exact noHub core
      · exact apart _ previous
      · exact extra_ne_boundary N noFour t six _ left
      · exact notSame middle
      · exact extra_ne_boundary N noFour t six _ right
    by_cases first : i = 0
    · subst i
      cases second
      · rfl
      · exact (sixCase (first_six N) distinct.symm).elim
    by_cases last : i = tip N
    · subst i
      cases second
      · exact (sixCase (second_six N) distinct).elim
      · rfl
    exact (fiveCase (five N i first last)).elim
  · rintro rfl
    exact (MixedRimStars.six_left N.rotation N.d N.sphere.cyclic N.arity
      (TwoTipFourRecognition.triangular N) t).2.1.symm

/-- The ordered labels before substituting actual vertices. -/
def slot (k : Fin 5) (i : Fin 12) : Fin 10 ⊕ Bool :=
  if zero : i = 0 then .inr false
  else if insert : i.val = 2*k.val+2 then .inr true
  else .inl ⟨i.val - (if i.val < 2*k.val+2 then 1 else 2),by
    have hi := i.isLt
    have hk := k.isLt
    split_ifs <;> omega⟩

private theorem slot_injective : ∀ k, Function.Injective (slot k) := by decide +kernel

theorem slot_surjective : ∀ k, Function.Surjective (slot k) := by decide +kernel

private def follows (t : Fin 10) : (Fin 10 ⊕ Bool) → (Fin 10 ⊕ Bool) → Prop
    | .inl a,.inl b => b = a+1 ∧ b ≠ 0 ∧ b ≠ t
    | .inl a,.inr b => a = (if b then t else 0) - 1
    | .inr a,.inl b => b = (if a then t else 0)
    | .inr _,.inr _ => False

private instance (t : Fin 10) (a b : Fin 10 ⊕ Bool) : Decidable (follows t a b) := by
  cases a <;> cases b <;> unfold follows <;> infer_instance

private theorem slot_step : ∀ k : Fin 5, ∀ i : Fin 12,
    follows ⟨2*k.val+1,by omega⟩ (slot k i) (slot k (i+1)) := by decide +kernel

def kIndex : Fin 5 := ⟨N.k,by have := N.bound; omega⟩
def label : Fin 10 ⊕ Bool → V :=
  Sum.elim (boundary N) (fun second => extraAt N (if second then tip N else 0))
def circuit (i : Fin 12) : V := label N (slot (kIndex N) i)

def incidentBefore (i : Fin 12) : Fin 10 :=
  (slot (kIndex N) i).elim id (fun second => if second then tip N else 0)

def incidentAfter (i : Fin 12) : Fin 10 :=
  (slot (kIndex N) i).elim (· + 1) (fun second => if second then tip N else 0)

theorem successive_contact (i : Fin 12) :
    incidentAfter N i = incidentBefore N (i + 1) := by
  have steps := slot_step (kIndex N) i
  change follows (tip N) (slot (kIndex N) i) (slot (kIndex N) (i+1)) at steps
  cases ha : slot (kIndex N) i <;> cases hb : slot (kIndex N) (i + 1)
  all_goals simp only [ha,hb,follows] at steps
  all_goals simp only [incidentAfter,incidentBefore,ha,hb,Sum.elim_inl,Sum.elim_inr,id_eq]
  · exact steps.1.symm
  · rw [steps,sub_add_cancel]
  · exact steps.symm

theorem circuit_injective (noFour : NoFour N)
    (distinct : extraAt N 0 ≠ extraAt N (tip N)) : Function.Injective (circuit N) := by
  have injective : Function.Injective (label N) := by
    rintro (a | a) (b | b) same
    · exact congrArg Sum.inl (boundary_injective N noFour same)
    · cases b
      · exact (extra_ne_boundary N noFour 0 (first_six N) a same.symm).elim
      · exact (extra_ne_boundary N noFour (tip N) (second_six N) a same.symm).elim
    · cases a
      · exact (extra_ne_boundary N noFour 0 (first_six N) b same).elim
      · exact (extra_ne_boundary N noFour (tip N) (second_six N) b same).elim
    · cases a <;> cases b
      · rfl
      · exact (distinct same).elim
      · exact (distinct same.symm).elim
      · rfl
  exact injective.comp (slot_injective (kIndex N))

theorem corner (i : Fin 12) :
    Corner N.rotation (rim N (incidentAfter N i)) (circuit N i) (circuit N (i+1)) := by
  have steps := slot_step (kIndex N) i
  change follows (tip N) (slot (kIndex N) i) (slot (kIndex N) (i+1)) at steps
  cases ha : slot (kIndex N) i with
  | inl a =>
    cases hb : slot (kIndex N) (i+1) with
    | inl b =>
      rw [ha,hb,follows] at steps
      obtain ⟨next,notFirst,notSecond⟩ := steps
      have before : a = b - 1 := by rw [next,add_sub_cancel_right]
      have read : incidentAfter N i = b := by
        simpa only [incidentAfter,ha,Sum.elim_inl] using next.symm
      rw [read,circuit,circuit,ha,hb,label,Sum.elim_inl,Sum.elim_inl,before]
      exact MixedRimStars.five_corner N.rotation N.d N.sphere.cyclic
        N.arity (TwoTipFourRecognition.triangular N) b (five N b notFirst notSecond)
    | inr b =>
      rw [ha,hb,follows] at steps
      let j := if b then tip N else 0
      have atA : a = j - 1 := steps
      simp only [incidentAfter,ha,Sum.elim_inl,atA,sub_add_cancel]
      rw [circuit,circuit,ha,hb,label,Sum.elim_inl,Sum.elim_inr,atA]
      exact MixedRimStars.six_left N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) j
  | inr a =>
    cases hb : slot (kIndex N) (i+1) with
    | inl b =>
      rw [ha,hb,follows] at steps
      let j := if a then tip N else 0
      have atB : b = j := steps
      have six : G.degree (rim N j) = 6 := by
        cases a
        · exact first_six N
        · exact second_six N
      simp only [incidentAfter,ha,Sum.elim_inr]
      rw [circuit,circuit,ha,hb,label,Sum.elim_inr,Sum.elim_inl,atB]
      exact MixedRimStars.six_right N.rotation N.d N.sphere.cyclic N.arity
        (TwoTipFourRecognition.triangular N) j six
    | inr b =>
      rw [ha,hb,follows] at steps
      exact steps.elim

theorem circuit_edges (i : Fin 12) : G.Adj (circuit N i) (circuit N (i+1)) := by
  exact (Corner.rotate N.rotation (TwoTipFourRecognition.triangular N) (corner N i)).1

end
end FourColor.TwoTipOuterIncidence
