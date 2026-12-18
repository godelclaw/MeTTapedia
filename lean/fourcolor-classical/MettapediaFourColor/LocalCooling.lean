import MettapediaFourColor.LocalWalk
import MettapediaFourColor.AugmentSupply

/-!
# Stabilizing arbitrary signs on a cubic graph

Reversing a vertex with two or more monochromatic edges loses at
least two and gains at most one. For *any* fixed matching, the number
of monochromatic edges outside it cannot increase during stabilization.
Intermediate fields in this argument need not be admissible states.
-/

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable

variable {V : Type} {G P : SimpleGraph V} {p q : V → F2} {x : V}

def turn (p : V → F2) (x i : V) := if i = x then p i + 1 else p i

theorem turn_ne (p : V → F2) (x : V) : turn p x x ≠ p x := by
  simp [turn]

theorem turn_off (p : V → F2) {i x : V} (h : i ≠ x) : turn p x i = p i :=
  by simp [turn,h]

theorem twice (p : V → F2) (x : V) : turn (turn p x) x = p := by
  funext i
  by_cases e : i = x
  · subst i
    have a : ∀ b : F2, b + 1 + 1 = b := by decide +kernel
    simp [turn,a]
  · simp [turn,e]

theorem commute (p : V → F2) (x y : V) : turn (turn p x) y = turn (turn p y) x := by
  funext i
  simp only [turn]
  split <;> split <;> simp_all

def Hot (G : SimpleGraph V) (p : V → F2) (x : V) :=
  ∃ a b, (req G p).Adj x a ∧ (req G p).Adj x b ∧ a ≠ b

theorem stable : Good G p ↔ ∀ x, ¬ Hot G p x := by
  constructor
  · rintro h i ⟨a,b,e,f,n⟩
    exact n (h.unique e f)
  · intro h
    exact ⟨fun _ _ e => e.1,fun i a b e f => Classical.byContradiction fun n =>
      h i ⟨a,b,e,f,n⟩⟩

theorem remove {y : V} (h : (req G p).Adj x y) :
    ¬ (req G (turn p x)).Adj x y := by
  intro a
  exact turn_ne p x (a.2.trans ((turn_off p h.ne.symm).trans h.2.symm))

theorem untouched {y : V} (b : Hot G p y) (eq : y ≠ x) (h : ¬ (req G p).Adj x y) :
    Hot G (turn p x) y := by
  obtain ⟨a,c,e,f,n⟩ := b
  have keep : ∀ t, (req G p).Adj y t → (req G (turn p x)).Adj y t := by
    intro t l
    have k : t ≠ x := fun z => h (z ▸ l.symm)
    exact ⟨l.1,by rw [turn_off p eq, turn_off p k, l.2]⟩
  exact ⟨a,c,keep a e,keep c f,n⟩

def Down (G : SimpleGraph V) (p q : V → F2) := ∃ x, Hot G p x ∧ q = turn p x

abbrev Cool (G : SimpleGraph V) := Relation.ReflTransGen (Down G)

variable [Fintype V] [DecidableRel G.Adj]

def edges (G : SimpleGraph V) (p : V → F2) : Finset (Sym2 V) := (req G p).edgeFinset

omit [DecidableRel G.Adj] in
theorem mem {i j : V} : s(i,j) ∈ edges G p ↔ (req G p).Adj i j :=
  mem_edgeFinset

def Exceptions (P : SimpleGraph V) (E : Finset (Sym2 V)) (G : SimpleGraph V) (p : V → F2) :=
  ∀ i j, (req G p).Adj i j → P.Adj i j ∨ s(i,j) ∈ E

theorem step (g : Geometry G) {a b : V} (e : (req G p).Adj x a)
    (f : (req G p).Adj x b) (ne : a ≠ b) :
    ∃ t, ∀ i j, (req G (turn p x)).Adj i j →
      s(i,j) = s(x,t) ∨ (req G p).Adj i j ∧ s(i,j) ≠ s(x,a) ∧ s(i,j) ≠ s(x,b) := by
  obtain ⟨t,_,_,all⟩ := last_neighbor g e.1 f.1 ne
  have incident : ∀ i, (req G (turn p x)).Adj x i → i = t := by
    intro i u
    rcases (all i).mp u.1 with h|h|h
    · exact (remove e (h ▸ u)).elim
    · exact h
    · exact (remove f (h ▸ u)).elim
  refine ⟨t,?_⟩
  intro i j h
  by_cases l : i = x
  · subst i
    exact .inl (by rw [incident j h])
  by_cases r : j = x
  · subst j
    exact .inl (by rw [incident i h.symm, Sym2.eq_swap])
  have no : ∀ y, s(i,j) ≠ s(x,y) := by
    intro y eq
    rcases Sym2.eq_iff.mp eq with a|a
    · exact l a.1
    · exact r a.2
  exact .inr ⟨⟨h.1,by simpa only [turn_off p l,turn_off p r] using h.2⟩,no _,no _⟩

theorem drop (g : Geometry G) (h : Hot G p x) :
    (edges G (turn p x)).card < (edges G p).card := by
  obtain ⟨a,b,e,f,n⟩ := h
  obtain ⟨t,ht⟩ := step g e f n
  let E := (edges G p).erase s(x,a)
  have bf : s(x,b) ∈ E := Finset.mem_erase.mpr
    ⟨by simp [n.symm,f.ne.symm],mem.mpr f⟩
  have sub : edges G (turn p x) ⊆ insert s(x,t) (E.erase s(x,b)) := by
    rintro ⟨i,j⟩ a'
    rcases ht i j (mem.mp a') with z|⟨z,l,r⟩
    · exact Finset.mem_insert.mpr (.inl z)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨r,Finset.mem_erase.mpr ⟨l,mem.mpr z⟩⟩)
  have k := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  rw [Finset.card_erase_add_one bf] at k
  exact k.trans_lt (Finset.card_erase_lt_of_mem (mem.mpr e))

theorem hold (g : Geometry G) (m : PairingChange G P)
    {E : Finset (Sym2 V)} (ex : Exceptions P E G p) (h : Hot G p x) :
    ∃ F : Finset (Sym2 V), F.card ≤ E.card ∧ Exceptions P F G (turn p x) := by
  have one : ∃ a b, (req G p).Adj x a ∧ (req G p).Adj x b ∧ a ≠ b ∧ s(x,a) ∈ E := by
    obtain ⟨a,b,e,f,n⟩ := h
    rcases ex x a e with k|k
    · exact ⟨b,a,f,e,n.symm,(ex x b f).resolve_left fun l => n (m.unique k l)⟩
    · exact ⟨a,b,e,f,n,k⟩
  obtain ⟨a,b,e,f,n,k⟩ := one
  obtain ⟨t,ht⟩ := step g e f n
  refine ⟨insert s(x,t) (E.erase s(x,a)),?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans_eq (Finset.card_erase_add_one k)
  intro i j a'
  rcases ht i j a' with z|⟨z,l,_⟩
  · exact .inr (Finset.mem_insert.mpr (.inl z))
  exact (ex _ _ z).imp_right fun u => Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨l,u⟩)

theorem cool_hold (g : Geometry G) (m : PairingChange G P)
    {E : Finset (Sym2 V)} (ex : Exceptions P E G p) (h : Cool G p q) :
    ∃ F : Finset (Sym2 V), F.card ≤ E.card ∧ Exceptions P F G q := by
  induction h with
  | refl => exact ⟨_,le_rfl,ex⟩
  | tail _ h ih =>
    obtain ⟨x,h,rfl⟩ := h
    obtain ⟨F,k,l⟩ := ih
    obtain ⟨Y,b,c⟩ := hold g m l h
    exact ⟨Y,b.trans k,c⟩

theorem settle (g : Geometry G) (p : V → F2) : ∃ u : Field G, Cool G p u.val := by
  generalize eq : (edges G p).card = n
  induction n using Nat.strong_induction_on generalizing p with
  | _ n ih =>
    by_cases b : Good G p
    · exact ⟨⟨p,b⟩,.refl⟩
    obtain ⟨x,h⟩ := not_forall.mp (mt stable.mpr b)
    have z := Classical.byContradiction h
    obtain ⟨u,l⟩ := ih _ ((drop g z).trans_eq eq) _ rfl
    exact ⟨u,.head ⟨x,z,rfl⟩ l⟩

end
end FourColor.Augment.Local
