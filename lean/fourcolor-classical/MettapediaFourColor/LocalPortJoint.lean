import MettapediaFourColor.LocalPortDivide

/-!
# Combining two boundary cuts on one exterior

Two turns are inspected before changing the colouring. The bits
record the sides of the two cuts and the pair of colours. Positions
with the same three bits must make the same change. A choice constant
on these classes lifts to actual whole components, even when distinct
positions of the boundary name the same vertex.
-/
namespace FourColor.Augment.Local.Port.Dual
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {k : ℕ} [NeZero k]
  {i j l r : Fin k} {a : Ink} {z : Fin k → W} {w t : Word k}

abbrev Fits (w t : Word k) (a : Ink) (i j l r : Fin k) :=
  (∀ x, t x = w x ∨ t x = w x + a) ∧
  ∀ x y, t x ≠ w x → t y = w y → bit a (w x) = bit a (w y) →
    (between i j x ↔ between i j y) → ¬ (between l r x ↔ between l r y)

omit [NeZero k] in
theorem Separates.fixed (h : Separates H p a z i j) {s t : Fin k}
    (walk : (Vertex.chains H p a).Reachable (z s) (z t)) :
    between i j s ↔ between i j t := by
  obtain ⟨b,flat,read⟩ := h
  have eq : b (z s) = b (z t) := by
    rw [reachable_iff_reflTransGen] at walk
    generalize z t = v at walk ⊢
    induction walk with
    | refl => rfl
    | tail _ e ih =>
      exact ih.trans (flat e.1 ((show ∀ x y a : Ink, x+y = a → bit a x = bit a y
        by decide +kernel) _ _ _ e.2))
  rw [← read,← read,eq]

variable [Finite W]

omit [NeZero k] in
theorem realize (ok : Vertex.Proper H p) (nz : a ≠ 0)
    (one : Separates H p a z i j) (two : Separates H p a z l r)
    (move : Fits (p ∘ z) t a i j l r) :
    ∃ q, Vertex.Route H p q ∧ q ∘ z = t := by
  classical
  let change (u : W) := ∃ x, t x ≠ p (z x) ∧ (Vertex.chains H p a).Reachable (z x) u
  let b (u : W) := if change u then a else 0
  let q (u : W) := p u + b u
  have edge {u v} (e : H.Adj u v) (bit_eq : bit a (p u) = bit a (p v)) : b u = b v := by
    have link : (Vertex.chains H p a).Adj u v := ⟨e, (show ∀ x y a : Ink, x ≠ y →
      a ≠ 0 → bit a x = bit a y → x+y = a by decide +kernel) _ _ _ (ok e) nz bit_eq⟩
    have eq : change u ↔ change v := by
      exact ⟨fun ⟨x,n,s⟩ => ⟨x,n,s.trans link.reachable⟩,
        fun ⟨x,n,s⟩ => ⟨x,n,s.trans link.symm.reachable⟩⟩
    simp only [b,eq]
  refine ⟨q,Vertex.translate ok nz ?_ ?_,?_⟩
  · intro u
    unfold q b
    split <;> simp
  · intro u v e
    by_cases h : bit a (p u) = bit a (p v)
    · unfold q
      rw [edge e h]
      exact (show ∀ x y z a : Ink, x+y = a ↔ x+z+(y+z) = a by decide +kernel) _ _ _ _
    have inv (s) : bit a (q s) = bit a (p s) := by
      unfold q b
      split
      · exact (show ∀ x a : Ink, bit a (x+a) = bit a x by decide +kernel) _ _
      rw [add_zero]
    have rule := (show ∀ x y a : Ink, x+y = a → bit a x = bit a y by decide +kernel)
    exact iff_of_false (fun t => h (rule _ _ _ t))
      (fun t => h ((inv u).symm.trans ((rule _ _ _ t).trans (inv v))))
  funext y
  by_cases same : t y = p (z y)
  · have no : ¬change (z y) := by
      rintro ⟨x,n,s⟩
      have beq : bit a (p (z x)) = bit a (p (z y)) := by
        rcases Vertex.two_colours s with h|h
        · rw [h]
        rw [h]
        exact (show ∀ x a : Ink, bit a x = bit a (x+a) by decide +kernel) _ _
      exact move.2 x y n same beq (one.fixed s) (two.fixed s)
    simp only [Function.comp_apply,q,b,ite_eq_right no,add_zero,same]
  have yes : change (z y) := ⟨y,same,.refl _⟩
  change p (z y) + b (z y) = t y
  rw [show b (z y) = a from ite_eq_left yes]
  exact ((move.1 y).resolve_left same).symm

def Reaches (P : Word k → Prop) (w : Word k) :=
  ∀ {W : Type} [Finite W] {H : SimpleGraph W} {z : Fin k → W},
    Divides H z → ∀ p, Vertex.Proper H p → p ∘ z = w →
      ∃ q, Vertex.Route H p q ∧ P (q ∘ z)

omit [Finite W] in
theorem stop {P : Word k → Prop} (done : P w) : Reaches P w :=
  fun _ p _ eq => ⟨p,.refl,eq.symm ▸ done⟩

abbrev GoodEnd (w : Word k) (a : Ink) (i j : Fin k) := j ≠ i ∧ Turn w a j

abbrev Give (w : Word k) (a : Ink) (i j l r : Fin k) (choices : List (Word k)) :=
  (choices.any fun t => decide (Fits w t a i j l r)) = true

omit [Finite W] in
theorem composeCuts {P : Word k → Prop} {choices : List (Word k)}
    (nz : a ≠ 0) (first : Turn w a i) (second : Turn w a l)
    (plan : ∀ j, GoodEnd w a i j → ∀ r, GoodEnd w a l r → Give w a i j l r choices)
    (next : ∀ t ∈ choices, Reaches P t) : Reaches P w := by
  intro W _ H z ring p ok h
  subst w
  obtain ⟨j,ne,y,m⟩ := ring p a i first
  obtain ⟨r,d,b,n⟩ := ring p a l second
  obtain ⟨v,mem,vf⟩ := List.any_eq_true.mp (plan j ⟨ne,y⟩ r ⟨d,b⟩)
  have f := of_decide_eq_true vf
  obtain ⟨q,path,e⟩ := realize ok nz m n f
  obtain ⟨q',tail,out⟩ := next v mem ring q (Vertex.route_proper ok path) e
  exact ⟨q',path.trans tail,out⟩

omit [Finite W] in
theorem singleCut {P : Word k → Prop} {choices : List (Word k)}
    (nz : a ≠ 0) (first : Turn w a i)
    (plan : ∀ j, GoodEnd w a i j → Give w a i j i j choices)
    (next : ∀ t ∈ choices, Reaches P t) : Reaches P w := by
  intro W _ H z ring p ok h
  subst w
  obtain ⟨j,ne,y,m⟩ := ring p a i first
  obtain ⟨v,mem,vf⟩ := List.any_eq_true.mp (plan j ⟨ne,y⟩)
  have f := of_decide_eq_true vf
  obtain ⟨q,path,e⟩ := realize ok nz m m f
  obtain ⟨q',tail,out⟩ := next v mem ring q (Vertex.route_proper ok path) e
  exact ⟨q',path.trans tail,out⟩

end FourColor.Augment.Local.Port.Dual
