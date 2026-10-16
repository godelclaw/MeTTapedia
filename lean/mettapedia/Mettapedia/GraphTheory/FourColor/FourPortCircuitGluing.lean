import Mettapedia.GraphTheory.FourColor.BoundarySmallCutViability
import Mathlib.Tactic.FinCases

/-! # Circuit components obtained by gluing two four-port pieces

Suppose every component of each piece meets a port, and its port relation
is one of the three pairings of four ports. The sewn graph has two
components if the pairings agree and one if they differ. The pieces can
have arbitrary size. Connectivity is transported through their actual
paths; there is no enumeration of their internal vertices or colourings.
-/

namespace Mettapedia.GraphTheory.FourColor.FourPortCircuitGluing

open GoertzelV24BoundaryEssentialGluing
open GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability

def mate : Fin 3 → Fin 4 → Fin 4 :=
  ![![1,0,3,2],![2,3,0,1],![3,2,1,0]]

def pairLabel : Fin 3 → Fin 4 → Fin 2 :=
  ![![0,0,1,1],![0,1,0,1],![0,1,1,0]]

private theorem label_invariant : ∀ i p, pairLabel i (mate i p) = pairLabel i p := by
  decide +kernel

private theorem label_surjective : ∀ i : Fin 3, Function.Surjective (pairLabel i) := by
  decide +kernel

private theorem equal_label_cases : ∀ i p q, pairLabel i p = pairLabel i q →
    q = p ∨ q = mate i p := by decide +kernel

private theorem distinct_mate_cases : ∀ i j : Fin 3, i ≠ j → ∀ p q : Fin 4,
    q = p ∨ q = mate i p ∨ q = mate j p ∨ q = mate i (mate j p) := by
  decide +kernel

noncomputable section

variable {V W E F : Type*} (H : Multigraph V E) (K : Multigraph W F)
  (left : Fin 4 → V) (right : Fin 4 → W)

abbrev Components := Quotient (componentSetoid (glue H K left right))

private theorem count_from_labels {A : Type*} (i j : Fin 3) (f : Fin 4 → A)
    (onto : Function.Surjective f)
    (outer : ∀ p, f (mate i p) = f p) (inner : ∀ p, f (mate j p) = f p)
    (cases : ∀ p q, f p = f q →
      q = p ∨ q = mate i p ∨ q = mate j p ∨ q = mate i (mate j p))
    (visibleH : ∀ v, ∃ p, H.Reach v (left p))
    (visibleK : ∀ v, ∃ p, K.Reach v (right p))
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate j p) :
    Nat.card (Components H K left right) = Nat.card A := by
  classical
  let l (v : V) : Fin 4 := (visibleH v).choose
  let r (v : W) : Fin 4 := (visibleK v).choose
  have hl (v : V) : H.Reach v (left (l v)) := (visibleH v).choose_spec
  have hr (v : W) : K.Reach v (right (r v)) := (visibleK v).choose_spec
  have constH {v w : V} (h : H.Reach v w) : f (l v) = f (l w) := by
    rcases (profileH _ _).mp ((reach_symm (hl v)).trans (h.trans (hl w))) with same | same
    · rw [same]
    · rw [same,outer]
  have constK {v w : W} (h : K.Reach v w) : f (r v) = f (r w) := by
    rcases (profileK _ _).mp ((reach_symm (hr v)).trans (h.trans (hr w))) with same | same
    · rw [same]
    · rw [same,inner]
  have lport (p : Fin 4) : f (l (left p)) = f p := by
    rcases (profileH p _).mp (hl (left p)) with same | same
    · rw [same]
    · rw [same,outer]
  have rport (p : Fin 4) : f (r (right p)) = f p := by
    rcases (profileK p _).mp (hr (right p)) with same | same
    · rw [same]
    · rw [same,inner]
  let anchor : V ⊕ W → Fin 4 := Sum.elim l r
  let label : V ⊕ W → A := fun v => f (anchor v)
  have hedge (e : E ⊕ F ⊕ Fin 4) :
      label ((glue H K left right).fst e) = label ((glue H K left right).snd e) := by
    rcases e with e | e | p
    · exact constH (.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩)
    · exact constK (.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩)
    · exact (lport p).trans (rport p).symm
  have constant {u v : V ⊕ W} (h : (glue H K left right).Reach u v) :
      label u = label v := by
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨e,_,ends⟩ := step
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ih.trans (hedge e)
      · exact ih.trans (hedge e).symm
  have leftLift {v w : V} (h : H.Reach v w) :
      (glue H K left right).Reach (.inl v) (.inl w) :=
    glue_reach_inl (avoidH := fun _ => False) (avoidG := fun _ => False)
      (fun _ h => h) h
  have rightLift {v w : W} (h : K.Reach v w) :
      (glue H K left right).Reach (.inr v) (.inr w) :=
    glue_reach_inr (avoidK := fun _ => False) (avoidG := fun _ => False)
      (fun _ h => h) h
  have seam (p : Fin 4) : (glue H K left right).Reach (.inl (left p)) (.inr (right p)) :=
    .single (glue_step_seam p not_false)
  have first (p : Fin 4) :
      (glue H K left right).Reach (.inl (left p)) (.inl (left (mate i p))) :=
    leftLift ((profileH p _).mpr (Or.inr rfl))
  have second (p : Fin 4) :
      (glue H K left right).Reach (.inl (left p)) (.inl (left (mate j p))) :=
    (seam p).trans ((rightLift ((profileK p _).mpr (Or.inr rfl))).trans
      (reach_symm (seam (mate j p))))
  have portReach (p q : Fin 4) (equal : f p = f q) :
      (glue H K left right).Reach (.inl (left p)) (.inl (left q)) := by
    rcases cases p q equal with rfl | rfl | rfl | rfl
    · exact .refl
    · exact first p
    · exact second p
    · exact (second p).trans (first (mate j p))
  have anchored (v : V ⊕ W) :
      (glue H K left right).Reach v (.inl (left (anchor v))) := by
    rcases v with v | v
    · exact leftLift (hl v)
    · exact (rightLift (hr v)).trans (reach_symm (seam (r v)))
  have converse {u v : V ⊕ W} (equal : label u = label v) :
      (glue H K left right).Reach u v :=
    (anchored u).trans ((portReach (anchor u) (anchor v) equal).trans
      (reach_symm (anchored v)))
  let observe : Components H K left right → A := Quotient.lift label (fun _ _ h => constant h)
  have injective : Function.Injective observe := by
    intro u v
    obtain ⟨u,rfl⟩ := Quotient.exists_rep u
    obtain ⟨v,rfl⟩ := Quotient.exists_rep v
    intro equal
    exact Quotient.sound (converse equal)
  have surjective : Function.Surjective observe := by
    intro a
    obtain ⟨p,hp⟩ := onto a
    exact ⟨Quotient.mk _ (.inl (left p)),(lport p).trans hp⟩
  exact Nat.card_congr (Equiv.ofBijective observe ⟨injective,surjective⟩)

/-- Equal port pairings close two components; distinct pairings close one.
Hidden components are excluded explicitly by the visibility hypotheses. -/
theorem component_count (i j : Fin 3)
    (visibleH : ∀ v, ∃ p, H.Reach v (left p))
    (visibleK : ∀ v, ∃ p, K.Reach v (right p))
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate j p) :
    Nat.card (Components H K left right) = if i = j then 2 else 1 := by
  classical
  by_cases same : i = j
  · subst j
    simpa using count_from_labels H K left right i i (pairLabel i)
      (label_surjective i) (label_invariant i) (label_invariant i)
      (fun p q h => (equal_label_cases i p q h).imp_right Or.inl)
      visibleH visibleK profileH profileK
  · simpa [same] using count_from_labels H K left right i j (fun _ => ())
      (fun _ => ⟨0,rfl⟩) (fun _ => rfl) (fun _ => rfl)
      (fun p q _ => distinct_mate_cases i j same p q)
      visibleH visibleK profileH profileK

end
end Mettapedia.GraphTheory.FourColor.FourPortCircuitGluing
