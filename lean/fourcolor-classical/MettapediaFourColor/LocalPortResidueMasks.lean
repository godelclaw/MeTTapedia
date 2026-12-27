import MettapediaFourColor.LocalPortResidueDiamonds

/-!
# Finite checks for a changing colour class

A list of proposed supersets need not partition the possible classes.
A single containment suffices, since the subgraph avoiding the
superset would still have to admit the other three colours.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
namespace Diamonds
noncomputable section
set_option backward.isDefEq.respectTransparency false

def awayFrom (E : Edges) (S : List ℕ) :=
  E.filter fun e => !(S.contains e.1 || S.contains e.2)

def subsets : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: r => let z := subsets r
              z ++ z.map (x :: ·)

theorem subset_filter (U : List ℕ) (f : ℕ → Bool) : U.filter f ∈ subsets U := by
  induction U with
  | nil => simp [subsets]
  | cons x r h =>
    rw [subsets,List.filter_cons]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,h,rfl⟩))
    exact List.mem_append.mpr (.inl h)

def onEdge (E : Edges) (f : ℕ → Bool) :=
  E.any fun e => f e.1 && f e.2

def includes (E : Edges) (f : ℕ → Bool) (S : List ℕ) :=
  E.all fun e => (!f e.1 || S.contains e.1) && (!f e.2 || S.contains e.2)

def covers (E : Edges) (U : List ℕ) (p : ℕ → Ink) (a : Ink) (sets : List (List ℕ)) :=
  (subsets U).all fun X =>
    let f i := if i ∈ U then X.contains i else decide (p i = a)
    onEdge E f || sets.any (includes E f)

def cuts (E : Edges) (ss : List (List ℕ × List Move)) :=
  ss.all fun z => endsBadly (awayFrom E z.1) z.2

variable {E : Edges} {q p : ℕ → Ink} {a b : Ink} {U : List ℕ}

theorem no_class {ss : List (List ℕ × List Move)}
    (cover : covers E U p a (ss.map Prod.fst)) (stop : cuts E ss)
    (h : good E q) (e : ∀ i, i ∉ U → (q i = b ↔ p i = a)) : False := by
  let X := U.filter fun i => decide (q i = b)
  let f (i : ℕ) := if i ∈ U then X.contains i else decide (p i = a)
  have read (i) : f i ↔ q i = b := by
    unfold f
    split
    · simp [X, *]
    rename_i t
    simp [e i t]
  have ok : (onEdge E f || (ss.map Prod.fst).any (includes E f)) = true :=
    List.all_eq_true.mp cover X (subset_filter _ _)
  rw [Bool.or_eq_true] at ok
  rcases ok with yes|yes
  · obtain ⟨l,r,c⟩ := List.any_eq_true.mp yes
    rw [Bool.and_eq_true] at c
    obtain ⟨u,v⟩ := c
    exact h _ r (((read _).mp u).trans ((read _).mp v).symm)
  obtain ⟨S,u,inc⟩ := List.any_eq_true.mp yes
  obtain ⟨⟨t,ms⟩,mem,rfl⟩ := List.mem_map.mp u
  have bad : endsBadly (awayFrom E t) ms := List.all_eq_true.mp stop _ mem
  apply exclude bad (q := q) (c := b)
  · exact fun _ l => h _ (List.mem_filter.mp l).1
  intro l hl
  obtain ⟨v,j⟩ := List.mem_filter.mp hl
  have z := List.all_eq_true.mp inc l v
  have res : ((!f l.1 || t.contains l.1) && (!f l.2 || t.contains l.2)) = true := z
  constructor
  · intro g
    simp [show f l.1 = true from (read _).mpr g] at res
    simp [res.1] at j
  intro g
  simp [show f l.2 = true from (read _).mpr g] at res
  simp [res.2] at j

end
end Diamonds
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Residues
