import MettapediaFourColor.LocalPortBlinkSwitch

/-!
# Five turns restore the rim and reverse the exterior choices
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}

/-- The vertex stays isolated, so that a spare name finishes immediately. -/
inductive Finish (G : SimpleGraph W) (x : W) : ℕ → (W → Ink) → Prop
  | ready {n : ℕ} {p : W → Ink} {c : Ink} : avoid G x p c → Finish G x n p
  | more {n : ℕ} {p q : W → Ink} :
      Vertex.Step (holeAt G x) p q → Finish G x n q → Finish G x (n + 1) p

def CutsAt (G : SimpleGraph W) (x : W) (z : Fin 5 → W) :=
  ∀ j, Divides (holeAt G x) (start z j)

theorem cuts_turn (h : CutsAt G x z) : CutsAt G x (turn z) := by
  intro j
  have e : start (turn z) j = start z (j+3) := by
    funext l; unfold start turn; rw [add_right_comm]
  rw [e]; exact h _

theorem cuts_start (h : CutsAt G x z) (i : Fin 5) : CutsAt G x (start z i) := by
  intro j
  have e : start (start z i) j = start z (i+j) := by
    funext l; unfold start; rw [add_assoc]
  rw [e]; exact h _

structure Waiting (G : SimpleGraph W) (x : W) (z : Fin 5 → W)
    (a b c d : Ink) (p : W → Ink) (n : ℕ) : Prop where
  ring : Ring G x z
  cuts : CutsAt G x z
  ok : Vertex.Proper (holeAt G x) p
  read : Readout p z a b c d
  no : ¬ Finish G x n p

theorem Waiting.advance (w : Waiting G x z a b c d p (n + 1)) :
    Waiting G x (turn z) c d b a (rotor G x z a c p) n ∧
    step G x z a b c d p (rotor G x z a c p) := by
  have disk : Divides (holeAt G x) z := by
    have e : start z 0 = z := by funext l; unfold start; simp
    exact e ▸ w.cuts 0
  rcases forward w.ring disk w.ok w.read with ⟨q,h,e,f⟩|⟨h,m⟩
  · exact (w.no (.more h (.ready f))).elim
  have ok := Vertex.route_proper w.ok (.single h)
  refine ⟨⟨w.ring.turn,cuts_turn w.cuts,ok,m,fun t => w.no (.more h t)⟩,?_⟩
  intro i u e
  exact opposed (e.read w.ring w.ok w.read) (e.moved.read w.ring.turn ok m)
    w.read.toNames (holds w.read.ab.symm w.read.bc) (holds w.read.ad.symm w.read.cd.symm)

def Beats (G : SimpleGraph W) (x : W) :
    ℕ → (Fin 5 → W) → Ink → Ink → Ink → Ink → (W → Ink) → W → Ink
  | 0,_,_,_,_,_,p => p
  | n+1,z,a,b,c,d,p => Beats G x n (turn z) c d b a (rotor G x z a c p)

theorem beats_five (p : W → Ink) (z : Fin 5 → W) (a b c d : Ink) :
    Beats G x 5 z a b c d p = fly G x z a b c d p := rfl

/-- Each of the n turns changes just one neighbour of the hole. -/
inductive BeatsAt (G : SimpleGraph W) (x : W) : ℕ → (W → Ink) → (W → Ink) → Prop
  | rest {p : W → Ink} : BeatsAt G x 0 p p
  | next {n : ℕ} {p q t : W → Ink} : Vertex.Step (holeAt G x) p q →
      (∃! i, G.Adj x i ∧ p i ≠ q i) → BeatsAt G x n q t → BeatsAt G x (n + 1) p t

theorem Waiting.alone (w : Waiting G x z a b c d p (n + 1)) :
    ∃! i, G.Adj x i ∧ p i ≠ rotor G x z a c p i := by
  have m := w.read
  have e := w.advance.1.read
  have s (j : Fin 5) (k : j ≠ 0) : p (z j) = rotor G x z a c p (z j) := by
    fin_cases j
    · exact (k rfl).elim
    exacts [m.gap.trans e.left.symm,m.second.trans e.right.symm,
      m.left.trans e.first.symm,m.right.trans e.gap.symm]
  refine ⟨z 0,⟨w.ring.center _,fun f => m.ac (m.first.symm.trans (f.trans e.second))⟩,?_⟩
  rintro i ⟨h,g⟩
  obtain ⟨j,rfl⟩ := w.ring.full i h
  exact congrArg z (Classical.byContradiction fun t => g (s j t))

theorem Waiting.solid (w : Waiting G x z a b c d p n) :
    BeatsAt G x n p (Beats G x n z a b c d p) := by
  induction n generalizing p z a b c d with
  | zero => exact .rest
  | succ n ih =>
    exact .next (changes_one w.ok (w.ring.center 0).ne.symm w.read.first w.read.ac)
      w.alone (ih w.advance.1)

/-! ## Orienting the row when no immediate colour is free -/

structure Disk (G : SimpleGraph W) (x : W) (z : Fin 5 → W) : Prop extends Ring G x z where
  cycle : Cyclic G z
  cuts : CutsAt G x z

theorem doubles (k : Ring G x z) (ok : Vertex.Proper (holeAt G x) p) :
    ∃ i : Fin 5, p (z i) = p (z (i + 2)) := by
  have adj (i) : p (z i) ≠ p (z (i + 1)) :=
    ok ⟨(k.center _).ne.symm,(k.center _).ne.symm,k.rim i⟩
  have bad : ¬ Function.Injective (p ∘ z) := fun h =>
    (show ¬ Fintype.card (Fin 5) ≤ Fintype.card Ink by decide) (Fintype.card_le_of_injective _ h)
  rw [Function.Injective] at bad
  push Not at bad
  obtain ⟨i,j,h,ne⟩ := bad
  rcases (show ∀ i j : Fin 5, i ≠ j → j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 by
    decide) i j ne with rfl|rfl|rfl|rfl
  · exact (adj _ h).elim
  · exact (adj _ h.symm).elim
  · exact ⟨_,h⟩
  exact ⟨_,h.symm⟩

theorem four_names (k : Ring G x z) (no : ¬ Finish G x n p)
    (same : p (z 0) = p (z 2)) :
    Readout p z (p (z 0)) (p (z 1)) (p (z 3)) (p (z 4)) := by
  let v : Fin 4 → Ink := ![p (z 0),p (z 1),p (z 3),p (z 4)]
  have full : Function.Surjective v := by
    intro t
    have e : ¬ avoid G x p t := fun h => no (.ready h)
    unfold avoid at e
    push Not at e
    obtain ⟨u,i,rfl⟩ := e
    obtain ⟨j,rfl⟩ := k.full _ i
    fin_cases j
    exacts [⟨0,rfl⟩,⟨1,rfl⟩,⟨0,same⟩,⟨2,rfl⟩,⟨3,rfl⟩]
  have f := (Fintype.bijective_iff_surjective_and_card v).mpr ⟨full,by decide⟩
  have s (i j : Fin 4) (ne : i ≠ j) := f.1.ne ne
  exact ⟨⟨s 0 1 (by decide),s 0 2 (by decide),s 0 3 (by decide),
    s 1 2 (by decide),s 1 3 (by decide),s 2 3 (by decide)⟩,rfl,rfl,same.symm,rfl,rfl⟩

theorem entry (d : Disk G x z) (ok : Vertex.Proper (holeAt G x) p)
    (no : ¬ Finish G x n p) :
    ∃ i a b c e, Waiting G x (start z i) a b c e p n := by
  obtain ⟨i,e⟩ := doubles d.toRing ok
  have h : p (start z i 0) = p (start z i 2) := by simpa [start] using e
  exact ⟨i,_,_,_,_,d.toRing.start i,cuts_start d.cuts i,ok,
    four_names (d.toRing.start i) no h,no⟩

/-! ## One circuit exchanges the two possible colours at every exterior corner -/

theorem BeatsAt.route (h : BeatsAt G x n p q) : Vertex.Route (holeAt G x) p q := by
  induction h with
  | rest => exact .refl
  | next e _ _ ih => exact .head e ih

theorem at_center (z : Fin 5 → W) (p : W → Ink) (a c : Ink) :
    rotor G x z a c p x = p x := by
  unfold rotor trade
  exact ite_eq_right (fun e => e.1.1 rfl)

theorem same_center (z : Fin 5 → W) (p : W → Ink) (a b c d : Ink) :
    fly G x z a b c d p x = p x := by
  simp only [fly,Function.comp_apply,at_center]

theorem Waiting.five (w : Waiting G x z a b c d p 5) :
    Readout (fly G x z a b c d p) z c d b a ∧
    inverted G x z a b c d p (fly G x z a b c d p) := by
  obtain ⟨h1,k1⟩ := w.advance
  obtain ⟨h2,k2⟩ := h1.advance
  obtain ⟨h3,k3⟩ := h2.advance
  obtain ⟨h4,k4⟩ := h3.advance
  obtain ⟨h5,k5⟩ := h4.advance
  refine ⟨?_,?_⟩
  · have h := h5.read
    rw [turn_five] at h
    exact h
  intro j u g
  have p1 := k1 j u g
  have p2 := k2 (shift j) u g.moved
  have p3 := k3 (shift (shift j)) u g.moved.moved
  have p4 := k4 (shift (shift (shift j))) u g.moved.moved.moved
  have p5 := k5 (shift (shift (shift (shift j)))) u g.moved.moved.moved.moved
  rw [shift_five] at p5
  exact ⟨p5.1.trans (p4.2.trans (p3.1.trans (p2.2.trans p1.1))),
    p5.2.trans (p4.1.trans (p3.2.trans (p2.1.trans p1.2)))⟩

theorem Waiting.returned (w : Waiting G x z a b c d p 5) (s : Equiv.Perm Ink)
    (e1 : s c = a) (e2 : s d = b) (e3 : s b = c) (e4 : s a = d) :
    Return G x z p (change x s (p x) (fly G x z a b c d p)) := by
  obtain ⟨k,g⟩ := w.five
  refine ⟨Function.update_self ..,?_,fun _ _ h => opposite w.read.toNames s e1 e2 e3 e4
    (h.read w.ring w.ok w.read) g h⟩
  intro i
  rw [change,Function.update_of_ne (w.ring.center _).ne.symm,Function.comp_apply]
  have v := w.read
  fin_cases i
  · exact (congrArg s k.first).trans (e1.trans v.first.symm)
  · exact (congrArg s k.gap).trans (e2.trans v.gap.symm)
  · exact (congrArg s k.second).trans (e1.trans v.second.symm)
  · exact (congrArg s k.left).trans (e3.trans v.left.symm)
  · exact (congrArg s k.right).trans (e4.trans v.right.symm)

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
