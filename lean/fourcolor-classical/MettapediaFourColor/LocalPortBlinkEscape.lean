import MettapediaFourColor.LocalPortBlinkLap

/-!
# Alternating circuits force an exit from two unmarked corners
-/
namespace FourColor.Augment.Local.Port.Vertex.Tally.Blink
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalOverlap
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable

section
variable {A : Type} {E : A → A → Prop} {B : Finset A} {a b : A} {n : ℕ}

inductive Trail (E : A → A → Prop) : ℕ → A → A → Prop
  | start (x : A) : Trail E 0 x x
  | more {i : ℕ} {x y z : A} : E x y → Trail E i y z → Trail E (i + 1) x z

theorem Trail.reach (h : Trail E n a b) : ReflTransGen E a b := by
  induction h with
  | start => exact .refl
  | more e _ ih => exact .head e ih

/-- Deleting the visited state preserves closure. Its successor has no
predecessor left, so the procedure has no cycles to search through. -/
theorem end_of_path (inj : ∀ {i j k}, E i k → E j k → i = j)
    (h : a ∈ B) (stay : ∀ i ∈ B, ∀ j, E i j → j ∈ B) (first : ∀ i ∈ B, ¬ E i a) :
    ∃ n < B.card, ∃ b ∈ B, Trail E n a b ∧ ∀ j, ¬ E b j := by
  classical
  induction B using Finset.strongInductionOn generalizing a with
  | _ B ih =>
    by_cases stop : ∀ j, ¬ E a j
    · exact ⟨0,Finset.card_pos.mpr ⟨_,h⟩,a,h,.start _,stop⟩
    push Not at stop
    obtain ⟨b,e⟩ := stop
    have stays : ∀ i ∈ B, ∀ j, E i j → j ∈ B.erase a := by
      intro i hi j ij
      exact Finset.mem_erase.mpr ⟨fun ja => first _ hi (ja ▸ ij),stay i hi j ij⟩
    obtain ⟨n,d,k,hk,l,g⟩ := ih _ (Finset.erase_ssubset h) (stays a h b e)
      (fun i hi => stays i (Finset.mem_erase.mp hi).2)
      (fun _ hi s => (Finset.mem_erase.mp hi).1 (inj s e))
    exact ⟨n + 1,lt_of_le_of_lt d (Finset.card_erase_lt_of_mem h),k,(Finset.mem_erase.mp hk).2,
      .more e l,g⟩

end

/-! ## Alternating circuits at the two ends of a defective edge -/

open Port.Dual Binary.Restore
variable {W : Type} {G : SimpleGraph W} {x y u v : W} {p q : W → Ink}
  {a b c d t : Ink} {z : Fin 5 → W} {S : Finset (W → Ink)} {i : Fin 5}
variable {n : ℕ} {r : W → Ink}
variable {w : Fin 5 → W}

structure Fault (G : SimpleGraph W) (x y : W) (p : W → Ink) : Prop where
  left : Vertex.Proper (holeAt G x) p
  right : Vertex.Proper (holeAt G y) p
  equal : p x = p y

theorem Fault.swap (h : Fault G x y p) : Fault G y x p := ⟨h.right,h.left,h.equal.symm⟩

theorem Fault.next (h : Fault G x y p) (xy : G.Adj x y) (l : Disk G x z)
    (e : Lap G x z p q) : Fault G x y q :=
  ⟨e.output,stays l.toRing e.returns e.output h.right,
    e.returns.center.trans (h.equal.trans (e.returns.at_neighbour l.toRing xy).symm)⟩

/-- Two sites visible from opposite sides, joined by an actual edge. -/
structure Across (G : SimpleGraph W) (x y u v : W) (z w : Fin 5 → W) : Prop where
  left : Disk G x z
  right : Disk G y w
  join : G.Adj x y
  first : Sight G x y u
  last : Sight G y x v
  edge : G.Adj u v

theorem Across.swap (h : Across G x y u v z w) : Across G y x v u w z :=
  ⟨h.right,h.left,h.join.symm,h.last,h.first,h.edge.symm⟩

theorem Across.half (h : Across G x y u v z w) (g : Fault G x y p)
    (miss : p u ≠ p x) (other : v ≠ x) (e : Lap G x z p q) :
    Fault G y x q ∧ q u = q y ∧ q v ≠ q y := by
  have j := g.next h.join h.left e
  have a := (e.changes h.left h.join.ne g.right h.first).mpr miss
  rw [j.equal] at a
  obtain ⟨_,_,_,_,c⟩ := h.first
  exact ⟨j.swap,a,fun f => j.left ⟨c.2.2.2.2.2,other,h.edge⟩ (a.trans f.symm)⟩

def DoubleLap (G : SimpleGraph W) (x y : W) (z w : Fin 5 → W) (p r : W → Ink) :=
  ∃ q, Lap G x z p q ∧ Lap G y w q r

theorem DoubleLap.backwards (e : DoubleLap G x y z w p r)
    (f : DoubleLap G x y z w q r) : p = q := by
  obtain ⟨_,a,b⟩ := e
  obtain ⟨_,c,d⟩ := f
  rw [← b.backwards d] at c
  exact a.backwards c

theorem Across.after (h : Across G x y u v z w) (g : Fault G x y p)
    (miss : p u ≠ p x) (other : v ≠ x) (e : DoubleLap G x y z w p r) :
    Fault G x y r ∧ r v = r x ∧ r u ≠ r x := by
  obtain ⟨q,a,b⟩ := e
  obtain ⟨t,_,s⟩ := h.half g miss other a
  exact h.swap.half t s (fun f => miss ((congrArg p f).trans g.equal.symm)) b

/-! ## The two empty outer corners force a finite repair without backtracking -/

variable [Finite W]

theorem DoubleLap.route (e : DoubleLap G x y z w p r) : Vertex.Route (away2 G x y) p r := by
  obtain ⟨q,a,b⟩ := e
  exact (common (pair_left G x y) a.input a.route).trans
    (common (pair_right G x y) b.input b.route)

theorem whole (h : Trail (DoubleLap G x y z w) n p q) :
    Vertex.Route (away2 G x y) p q := by
  induction h with
  | start => exact .refl
  | more e _ ih => exact e.route.trans ih

omit [Finite W] in
theorem last_lap (h : Across G x y u v z w) (g : Fault G x y p)
    (endPath : ∀ q, ¬ DoubleLap G x y z w p q) :
    Finish G x 5 p ∨ ∃ q, Lap G x z p q ∧ Finish G y 5 q := by
  refine or_iff_not_imp_left.mpr fun no => ?_
  obtain ⟨q,e⟩ := proceed h.left g.left no
  refine ⟨q,e,?_⟩
  by_contra bad
  obtain ⟨r,f⟩ := proceed h.right (g.next h.join h.left e).right bad
  exact endPath _ ⟨q,e,f⟩

omit [Finite W] in
/-- A repair schedule is a sequence of complete double circuits and then
a short finish at one of the two ends. -/
def Schedule (G : SimpleGraph W) (x y : W) (z w : Fin 5 → W) (p : W → Ink) (n : ℕ) :=
  ∃ q, Trail (DoubleLap G x y z w) n p q ∧ Fault G x y q ∧
    (Finish G x 5 q ∨ ∃ r, Lap G x z q r ∧ Finish G y 5 r)

theorem Schedule.fill (h : Across G x y u v z w) (e : Schedule G x y z w p n) :
    ∃ r, Vertex.Route (away2 G x y) p r ∧ Vertex.Proper G r := by
  obtain ⟨q,k,f,t⟩ := e
  rcases t with a|⟨b,i,j⟩
  · obtain ⟨r,g,v⟩ := a.place f.left
    exact ⟨_,(whole k).trans (common (pair_left G x y) f.left g),v⟩
  have b1 := (f.next h.join h.left i).right
  obtain ⟨r,g,v⟩ := j.place b1
  exact ⟨_,(whole k).trans ((common (pair_left G x y) i.input i.route).trans
    (common (pair_right G x y) b1 g)),v⟩

/-- Only fields of the actual exterior class are counted. The two
endpoints are still named, even though their incident edges are absent. -/
def available (G : SimpleGraph W) (x y u : W) (S : Finset (W → Ink)) :=
  S.filter fun p => Fault G x y p ∧ p u ≠ p x

theorem schedule (h : Across G x y u v z w) (g : Fault G x y p)
    (a : p u ≠ p x) (b : p v ≠ p x) (cl : Moment.Closed (away2 G x y) S)
    (hp : p ∈ S) : ∃ n < (available G x y u S).card, Schedule G x y z w p n := by
  have init : p ∈ available G x y u S := Finset.mem_filter.mpr ⟨hp,g,a⟩
  have after : ∀ j ∈ available G x y u S, ∀ k, DoubleLap G x y z w j k →
      k ∈ available G x y u S ∧ k v = k x := by
    intro j hj k e
    obtain ⟨l,m,t⟩ := Finset.mem_filter.mp hj
    obtain ⟨d,r,f⟩ := h.after m t (fun w => b (congrArg p w)) e
    exact ⟨Finset.mem_filter.mpr ⟨along cl l e.route,d,f⟩,r⟩
  obtain ⟨n,k,q,hq,r,last⟩ := end_of_path (E := DoubleLap G x y z w)
    (fun e f => e.backwards f) init (fun i j l e => (after i j l e).1)
    (fun i j e => b (after i j p e).2)
  have f := (Finset.mem_filter.mp hq).2.1
  exact ⟨n,k,q,r,f,last_lap h f last⟩

theorem escape (h : Across G x y u v z w) (g : Fault G x y p)
    (a : p u ≠ p x) (b : p v ≠ p x) :
    ∃ q, Vertex.Route (away2 G x y) p q ∧ Vertex.Proper G q := by
  let := Fintype.ofFinite W
  have ok : Vertex.Proper (away2 G x y) p := fun _ _ e => g.left (pair_left G x y e)
  have cl : Moment.Closed (away2 G x y) (Binary.reach (away2 G x y) p) :=
    ⟨fun _ h => Vertex.route_proper ok (Binary.member.mp h),
      fun _ h _ s => Binary.member.mpr ((Binary.member.mp h).tail s)⟩
  obtain ⟨_,_,e⟩ := schedule h g a b cl (Binary.member.mpr .refl)
  exact e.fill h

end
end FourColor.Augment.Local.Port.Vertex.Tally.Blink
