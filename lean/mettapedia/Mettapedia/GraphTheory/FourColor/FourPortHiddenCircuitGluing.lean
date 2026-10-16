import Mettapedia.GraphTheory.FourColor.FourPortCircuitGluing
import Mettapedia.GraphTheory.FourColor.StarAttachmentComponents

/-! # Four-port sewing retains every hidden component

Only the two port-visible components can merge when a four-port piece
is sewn on. Hidden exterior components persist unchanged. Consequently
the full sewn count plus two equals the full exterior count plus the
visible sewn count. No exterior visibility hypothesis is imposed.
-/

namespace Mettapedia.GraphTheory.FourColor.FourPortHiddenCircuitGluing

open GoertzelV24BoundaryEssentialGluing GoertzelV24BoundaryEssentialGluing.Multigraph
open BoundarySmallCutViability
open FourPortCircuitGluing (mate pairLabel)

private theorem label_mate : ∀ i p, pairLabel i (mate i p) = pairLabel i p := by decide +kernel
private theorem label_onto : ∀ i : Fin 3, Function.Surjective (pairLabel i) := by decide +kernel
private theorem label_cases : ∀ i p q, pairLabel i p = pairLabel i q ↔ q = p ∨ q = mate i p := by
  decide +kernel
private theorem distinct_cases : ∀ i j : Fin 3, i ≠ j → ∀ p q : Fin 4,
    q = p ∨ q = mate i p ∨ q = mate j p ∨ q = mate i (mate j p) := by decide +kernel

noncomputable section

abbrev Components {V E : Type*} (G : Multigraph V E) := Quotient (componentSetoid G)

private theorem map_reach {U V E F : Type*} (G : Multigraph U E) (H : Multigraph V F)
    (f : U → V) (edges : ∀ e, H.Reach (f (G.fst e)) (f (G.snd e)))
    {u v : U} (path : G.Reach u v) : H.Reach (f u) (f v) := by
  induction path with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨e,_,ends⟩ := step
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ih.trans (edges e)
    · exact ih.trans (reach_symm (edges e))

private def componentEquiv {U V E F : Type*} (G : Multigraph U E) (H : Multigraph V F)
    (f : U → V) (g : V → U)
    (forward : ∀ e, H.Reach (f (G.fst e)) (f (G.snd e)))
    (backward : ∀ e, G.Reach (g (H.fst e)) (g (H.snd e)))
    (gf : ∀ u, G.Reach (g (f u)) u) (fg : ∀ v, H.Reach (f (g v)) v) :
    Components G ≃ Components H where
  toFun := Quotient.map f (fun _ _ h => map_reach G H f forward h)
  invFun := Quotient.map g (fun _ _ h => map_reach H G g backward h)
  left_inv q := Quotient.inductionOn q (fun u => Quotient.sound (gf u))
  right_inv q := Quotient.inductionOn q (fun v => Quotient.sound (fg v))

variable {V W E F : Type*} (H : Multigraph V E) (K : Multigraph W F)
  (left : Fin 4 → V) (right : Fin 4 → W)

private theorem left_lift {v w : V} (h : H.Reach v w) :
    (glue H K left right).Reach (.inl v) (.inl w) :=
  glue_reach_inl (avoidH := fun _ => False) (avoidG := fun _ => False) (fun _ h => h) h

private theorem right_lift {v w : W} (h : K.Reach v w) :
    (glue H K left right).Reach (.inr v) (.inr w) :=
  glue_reach_inr (avoidK := fun _ => False) (avoidG := fun _ => False) (fun _ h => h) h

private theorem seam (p : Fin 4) :
    (glue H K left right).Reach (.inl (left p)) (.inr (right p)) :=
  .single (glue_step_seam p not_false)

/-- Equal pairings do not merge any exterior components, visible or hidden. -/
theorem equal_count (i : Fin 3)
    (visibleK : ∀ w, ∃ p, K.Reach w (right p))
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate i p) :
    Nat.card (Components (glue H K left right)) = Nat.card (Components H) := by
  let anchor (w : W) : Fin 4 := (visibleK w).choose
  have anchored (w : W) : K.Reach w (right (anchor w)) := (visibleK w).choose_spec
  have reflect {p q} (path : K.Reach (right p) (right q)) : H.Reach (left p) (left q) :=
    (profileH p q).mpr ((profileK p q).mp path)
  let f : V ⊕ W → V := Sum.elim id (fun w => left (anchor w))
  apply Nat.card_congr
  apply componentEquiv (glue H K left right) H f Sum.inl
  · rintro (e | e | p)
    · exact .single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩
    · exact reflect ((reach_symm (anchored (K.fst e))).trans
        ((Relation.ReflTransGen.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩).trans
          (anchored (K.snd e))))
    · exact reflect (anchored (right p))
  · intro e
    exact left_lift H K left right (.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩)
  · rintro (v | w)
    · exact .refl
    · exact (seam H K left right (anchor w)).trans
        (right_lift H K left right (reach_symm (anchored w)))
  · intro v
    exact .refl

private theorem all_ports_reach (i j : Fin 3) (different : i ≠ j)
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate j p)
    (p q : Fin 4) : (glue H K left right).Reach (.inl (left p)) (.inl (left q)) := by
  have first (p) := left_lift H K left right ((profileH p _).mpr (.inr rfl))
  have second (p) := (seam H K left right p).trans
    ((right_lift H K left right ((profileK p _).mpr (.inr rfl))).trans
      (reach_symm (seam H K left right (mate j p))))
  rcases distinct_cases i j different p q with rfl | rfl | rfl | rfl
  · exact .refl
  · exact first p
  · exact second p
  · exact (second p).trans (first (mate j p))

/-- Distinct pairings merge precisely the two components touching ports.
Collapsing the sewn piece to a star retains every other component. -/
theorem distinct_star_count (i j : Fin 3) (different : i ≠ j)
    (visibleK : ∀ w, ∃ p, K.Reach w (right p))
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate j p) :
    Nat.card (Components (glue H K left right)) =
      Nat.card (Components (StarAttachmentComponents.attach H left)) := by
  let f : V ⊕ W → V ⊕ Unit := Sum.elim Sum.inl (fun _ => .inr ())
  let g : V ⊕ Unit → V ⊕ W := Sum.elim Sum.inl (fun _ => .inr (right 0))
  have port (p q) := all_ports_reach H K left right i j different profileH profileK p q
  apply Nat.card_congr
  apply componentEquiv (glue H K left right) (StarAttachmentComponents.attach H left) f g
  · rintro (e | e | p)
    · exact left_lift H _ left _ (.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩)
    · exact .refl
    · exact .single (glue_step_seam p not_false)
  · rintro (e | e | p)
    · exact left_lift H K left right (.single ⟨e,not_false,.inl ⟨rfl,rfl⟩⟩)
    · exact e.elim
    · exact (port p 0).trans (seam H K left right 0)
  · rintro (v | w)
    · exact .refl
    · obtain ⟨p,path⟩ := visibleK w
      exact (reach_symm (seam H K left right 0)).trans ((port 0 p).trans
        ((seam H K left right p).trans (right_lift H K left right (reach_symm path))))
  · rintro (v | ⟨⟩) <;> exact .refl

/-- The two visible exterior components are counted separately from all
hidden components. Their number comes from the actual port relation. -/
theorem touched_count (i : Fin 3)
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p) :
    Nat.card {q : Components H // StarAttachmentComponents.touched H left q} = 2 := by
  classical
  let T := {q : Components H // StarAttachmentComponents.touched H left q}
  let anchor (q : T) : Fin 4 := q.property.choose
  have based (q : T) : (Quotient.mk (componentSetoid H) (left (anchor q))) = q.val :=
    q.property.choose_spec
  have labels {p q} (path : H.Reach (left p) (left q)) : pairLabel i p = pairLabel i q :=
    (label_cases i p q).mpr ((profileH p q).mp path)
  let observe (q : T) := pairLabel i (anchor q)
  have injective : Function.Injective observe := by
    intro q r equal
    have path := (profileH (anchor q) (anchor r)).mpr ((label_cases i _ _).mp equal)
    exact Subtype.ext ((based q).symm.trans ((Quotient.sound path).trans (based r)))
  have onto : Function.Surjective observe := by
    intro a
    obtain ⟨p,hp⟩ := label_onto i a
    let q : T := ⟨Quotient.mk _ (left p),p,rfl⟩
    have path : H.Reach (left (anchor q)) (left p) := Quotient.exact (based q)
    exact ⟨q,(labels path).trans hp⟩
  exact (Nat.card_congr (Equiv.ofBijective observe ⟨injective,onto⟩)).trans (by simp)

/-- The full count law: hidden exterior components survive unchanged. -/
theorem component_count [Fintype V] (i j : Fin 3)
    (visibleK : ∀ w, ∃ p, K.Reach w (right p))
    (profileH : ∀ p q, H.Reach (left p) (left q) ↔ q = p ∨ q = mate i p)
    (profileK : ∀ p q, K.Reach (right p) (right q) ↔ q = p ∨ q = mate j p) :
    Nat.card (Components (glue H K left right)) + 2 =
      Nat.card (Components H) + (if i = j then 2 else 1) := by
  classical
  by_cases same : i = j
  · subst j
    rw [equal_count H K left right i visibleK profileH profileK]
    simp
  · rw [distinct_star_count H K left right i j same visibleK profileH profileK]
    have count := StarAttachmentComponents.component_count H left
    rw [touched_count H left i profileH] at count
    simpa [same] using count

end
end Mettapedia.GraphTheory.FourColor.FourPortHiddenCircuitGluing
