import MettapediaFourColor.LocalPortMomentShort
import MettapediaFourColor.LocalPortExpose

/-!
# Growing a saturated pentagon

Each pattern retains a pentagon and imposes at most one more comparison.
An ear keeps the edge on which it is inserted. Two successive ears
keep one intermediate diagonal in addition to the pentagon. A fold
duplicates a pentagon vertex with one new neighbour between its copies.

A count refers to all the fields with one specified pattern of equalities.
The witnesses are fields in the given exterior class. The decomposition
is integral and need not be unique.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
variable {n k r : ℕ} [NeZero n] {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {v w : Word n} {z : Fin n → W} {S : Finset (W → Ink)}

inductive Link (n : ℕ) where
  | none
  | edge (i j : Fin n)
  | fold (i j : Fin n)

structure Pattern (n : ℕ) where
  core : Fin 5 → Fin n
  extra : Link n

def Link.test : Link n → Word n → Bool
  | .none, _ => true
  | .edge a b, w => decide (w a ≠ w b)
  | .fold a b, w => decide (w a = w b)

def Pattern.permits (t : Pattern n) (w : Word n) : Bool :=
  t.extra.test w && decide (Proper (w ∘ t.core) ∧ Full (w ∘ t.core))

omit [NeZero n] in
theorem Pattern.five {t : Pattern n} (ok : t.permits w) :
    Proper (w ∘ t.core) ∧ Full (w ∘ t.core) :=
  of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).2

omit [NeZero n] in
theorem Pattern.same (t : Pattern n) {f : Ink → Ink} (bij : Function.Bijective f) :
    t.permits (f ∘ w) = t.permits w := by
  have full : Full (f ∘ w ∘ t.core) ↔ Full (w ∘ t.core) := by
    constructor
    · intro a c
      obtain ⟨i,h⟩ := a (f c)
      exact ⟨i,bij.1 h⟩
    intro a c
    obtain ⟨b,rfl⟩ := bij.2 c
    obtain ⟨i,h⟩ := a b
    exact ⟨i,congrArg f h⟩
  have edge : t.extra.test (f ∘ w) = t.extra.test w := by
    cases t.extra <;> simp only [Link.test,Function.comp_apply,bij.1.eq_iff,ne_eq]
  simp only [permits,edge,Function.comp_assoc,full,Proper,Function.comp_apply,ne_eq,bij.1.eq_iff]

abbrev Like (w v : Word n) := ∀ i j, w i = w j ↔ v i = v j

def copies (S : Finset (W → Ink)) (z : Fin n → W) (w : Word n) : ℤ :=
  ∑ p ∈ S, if Like (p ∘ z) w then 1 else 0

def Describes (P : Fin k → Pattern n) (S : Finset (W → Ink)) (z : Fin n → W)
    (test : Word n → Prop) (a : Fin k → ℤ) :=
  (∀ i, 0 ≤ a i) ∧ ∀ w, test w →
    copies S z w = ∑ i, if (P i).permits w then a i else 0

def byTag (S : Finset (W → Ink)) (z : Fin n → W) (tag : Word n → Fin r) (i : Fin r) : ℤ :=
  ∑ p ∈ S, if tag (p ∘ z) = i then 1 else 0

omit [NeZero n] in
theorem of_tag {test : Word n → Prop} (tag : Word n → Fin r)
    (faithful : ∀ v w, test v → test w → (tag v = tag w ↔ Like v w))
    (ok : ∀ p ∈ S, test (p ∘ z)) (hw : test w) :
    copies S z w = byTag S z tag (tag w) := by
  apply Finset.sum_congr rfl
  intro p hp
  simp only [faithful _ _ (ok p hp) hw]

omit [NeZero n] in
theorem positive (tag : Word n → Fin r) (i : Fin r) : 0 ≤ byTag S z tag i := by
  exact Finset.sum_nonneg fun _ _ => by split <;> simp

omit [NeZero n] in
theorem restore_names [Finite W] (ok : Vertex.Proper H q) (e : Like (q ∘ z) w) :
    ∃ r, Vertex.Route H q r ∧ r ∘ z = w := by
  suffices each : ∀ s : Finset (Fin n),
      ∃ r, Vertex.Route H q r ∧ Like (r ∘ z) w ∧ ∀ i ∈ s, r (z i) = w i by
    obtain ⟨r,l,_,f⟩ := each Finset.univ
    exact ⟨r,l,funext fun i => f i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨q,.refl,e,by simp⟩
  | @insert i s off ih =>
    obtain ⟨r,l,d,f⟩ := ih
    refine ⟨_,l.trans (swap_route (Vertex.route_proper ok l) (r (z i)) (w i)),?_,?_⟩
    · intro j k
      exact (Equiv.swap _ _).injective.eq_iff.trans (d j k)
    intro j h
    rcases Finset.mem_insert.mp h with rfl|a
    · exact Equiv.swap_apply_left _ _
    by_cases eq : r (z j) = r (z i)
    · simp only [Function.comp_apply,eq,Equiv.swap_apply_left,(d j i).mp eq]
    have right : r (z j) ≠ w i := (f j a).trans_ne (mt (d j i).mpr eq)
    exact (Equiv.swap_apply_of_ne_of_ne eq right).trans (f _ a)

omit [NeZero n] in
theorem field [Finite W] (ok : Vertex.Proper H p) (inside : ∀ q ∈ S, Vertex.Route H p q)
    (pos : 0 < copies S z w) : ∃ q, Vertex.Route H p q ∧ q ∘ z = w := by
  by_contra fail
  have zero : copies S z w = 0 := by
    apply Finset.sum_eq_zero
    intro q h
    split
    · rename_i e
      have l := inside q h
      obtain ⟨r,m,f⟩ := restore_names (Vertex.route_proper ok l) e
      exact (fail ⟨_, l.trans m, f⟩).elim
    rfl
  exact pos.ne' zero

omit [NeZero n] in
theorem Describes.hits {P : Fin k → Pattern n} {test : Word n → Prop} {a : Fin k → ℤ}
    (law : Describes P S z test a) {i : Fin k} (pos : 0 < a i)
    (hw : test w) (yes : (P i).permits w) : 0 < copies S z w := by
  rw [law.2 w hw]
  have e : 0 < (if (P i).permits w then a i else 0) := by simpa [yes]
  exact e.trans_le (Finset.single_le_sum (f := fun j => if (P j).permits w then a j else 0)
    (fun j _ => by split <;> first | exact law.1 j | rfl) (Finset.mem_univ i))

/-- Split three populations into two totals by filling the first total in order. -/
theorem split_three {u v w p q : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (sum : p + q = u + v + w) :
    ∃ a b c d e f : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e ∧ 0 ≤ f ∧
      a+d = u ∧ b+e = v ∧ c+f = w ∧ a+b+c = p ∧ d+e+f = q := by
  let a := min u p
  let b := min v (p-a)
  let c := p-a-b
  exact ⟨a,b,c,u-a,v-b,w-c,by unfold c b a; omega⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
