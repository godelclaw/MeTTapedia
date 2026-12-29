import MettapediaFourColor.LocalPortFreezeMoves

/-!
# Executing arbitrary choices in arbitrary order
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

/-- A list supplies a schedule only. The mathematical field depends
just on which sectors have already been visited. -/
def stage (c : Circle I) (f : I → Bool) (l : List ↥c.marked) : Plan c where
  swap s i := decide (i ∈ l.map Subtype.val ∧ f i = s)
  lift i := decide (i ∈ l.map Subtype.val ∧ f i = true)
  selected := by
    intro s i d
    obtain ⟨r,_⟩ := of_decide_eq_true d
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp r
    exact u.property
  ready := fun _ e => e

omit [Fintype I] in
theorem empty (f : I → Bool) : c.stage f [] = c.initial := by
  apply Plan.ext <;> simp [stage,initial]

omit [Fintype I] in
theorem fresh (f : I → Bool) (l : List ↥c.marked) (i : ↥c.marked) (e : i ∉ l) :
    (c.stage f l).swap (f i) i = false := by
  simp [stage,e]

omit [Fintype I] in
theorem add (f : I → Bool) (l : List ↥c.marked) (i : ↥c.marked) :
    (c.stage f l).play (f i) i i.property = c.stage f (i::l) := by
  apply Plan.ext
  · intro s j
    by_cases q : i.val = j
    · subst j
      cases z : f i <;> cases s <;> simp [Plan.play,Plan.finish,Plan.start,stage,z]
    cases z : f i <;> simp [Plan.play,Plan.finish,Plan.start,stage,q,Ne.symm q]
  intro j
  by_cases q : i.val = j
  · subst j
    cases z : f i <;> simp [Plan.play,Plan.finish,Plan.start,stage,z]
  cases z : f i <;> simp [Plan.play,Plan.finish,Plan.start,stage,q,Ne.symm q]

omit [Fintype I] in
theorem final_stage (f : I → Bool) (l : List ↥c.marked) (all : ∀ i, i ∈ l) :
    c.stage f l = c.chooseSide f := by
  have items (j : I) : j ∈ l.map Subtype.val ↔ j ∈ c.marked := by
    constructor
    · intro m
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
      exact u.property
    intro m
    exact List.mem_map.mpr ⟨⟨j,m⟩,all _,rfl⟩
  apply Plan.ext <;> simp only [stage,chooseSide,items] <;> intros <;> trivial

theorem schedule (f : I → Bool) (l : List ↥c.marked) (simple : l.Nodup) (n : ℕ)
    (fits : ∀ i ∈ l, (if f i then h + 1 else h + 2) ≤ n) :
    ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) ((c.stage f l).paint h) := by
  induction l with
  | nil => rw [empty]
  | cons i l ih =>
    obtain ⟨new,nd⟩ := List.nodup_cons.mp simple
    rw [← add]
    exact (ih nd fun j m => fits j (List.mem_cons_of_mem _ m)).trans
      ((c.stage f l).play_steps (f i) i.property (fresh f l i new) h n
        (fits _ (List.mem_cons_self)))

theorem run (f : I → Bool) (n : ℕ)
    (fits : ∀ i ∈ c.marked, (if f i then h + 1 else h + 2) ≤ n) :
    ReflTransGen (Pick (c.opened h) n) (c.initial.paint h) ((c.chooseSide f).paint h) := by
  let l := (Finset.univ : Finset ↥c.marked).toList
  have all (i) : i ∈ l := by simp [l]
  rw [← final_stage _ l all]
  exact schedule f l (Finset.nodup_toList _) n (fun i _ => fits i i.property)

theorem any (c : Circle I) (h : ℕ) (f : I → Bool) :
    ReflTransGen (Pick (c.opened h) (h + 2)) (c.initial.paint h) ((c.chooseSide f).paint h) ∧
    Proper (c.mesh h) ((c.chooseSide f).paint h) :=
  ⟨run f _ (by intros; split <;> omega),paint_all c h f⟩

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
