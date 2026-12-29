import MettapediaFourColor.LocalPortFreezeMetric

/-!
# Sharp geometric reach of legal and Kempe moves
-/
namespace FourColor.Augment.Local.Port.Vertex.Freeze
open SimpleGraph Relation Equiv Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Circle
variable {I : Type} [Fintype I] [DecidableEq I] {c : Circle I} {h : ℕ}
open Node
local notation "V" => Node c h

/-- Measure the changed sites using distance in the original closed
graph. A move can be any legal change inside the chosen ball. -/
def Ball (c : Circle I) (h r : ℕ) (p q : Node c h → Ink) :=
  Proper (c.opened h) q ∧
  ∃ x, ∀ i, p i ≠ q i → (c.mesh h).dist x i ≤ r

def Diameter (c : Circle I) (h r : ℕ) (p q : Node c h → Ink) :=
  Proper (c.opened h) q ∧ ∀ i j, p i ≠ q i → p j ≠ q j → (c.mesh h).dist i j ≤ r

variable {p q : Node c h → Ink} {r : ℕ}

theorem arc (b : c.Ball h r p q) : c.Diameter h (2 * r) p q := by
  obtain ⟨ok,x,b⟩ := b
  refine ⟨ok,fun i j d e => ?_⟩
  have t := (c.connected_graph h).dist_triangle (u := i) (v := x) (w := j)
  have a := b i d
  rw [dist_comm] at a
  rw [two_mul]
  exact t.trans (Nat.add_le_add a (b j e))

theorem small_diameter (m : c.Diameter h r p q) (e : r < h) : Miss (c.opened h) p q := by
  refine ⟨m.1,fun s => ?_⟩
  by_contra nf
  push Not at nf
  obtain ⟨v,a⟩ := nf 0
  obtain ⟨w,b⟩ := nf (Fin.last h)
  exact (not_lt_of_ge ((far s v w).trans (m.2 _ _ b a))) e

theorem lower_radius {i : I} (active : c.marked.Nonempty) (m : i ∉ c.marked)
    (ok : Proper (c.mesh h) p)
    (rte : ReflTransGen (c.Ball h r) (c.initial.paint h) p) : h ≤ 2 * r := by
  by_contra! less
  apply locked active m (c.keep h) _ ok
  exact ReflTransGen.mono (fun _ _ d => small_diameter (arc d) less) _ _ rte

/-- All three upper bounds hold along one history of actual components. -/
def Tight (c : Circle I) (h : ℕ) (p q : Node c h → Ink) :=
  Pick (c.opened h) (h + 1) p q ∧ c.Ball h ((h + 1) / 2) p q ∧ c.Diameter h h p q

theorem in_column (s : Bool) (i : I) (step : Pick (c.opened h) (h + 1) p q)
    (d : ∀ x, p x ≠ q x → ∃ j, x = ring s j (i, true)) :
    c.Tight h p q := by
  refine ⟨step,⟨step.2.1,ring s ⟨h/2,by omega⟩ (i,true),?_⟩,step.2.1,?_⟩
  · intro x n
    obtain ⟨j,rfl⟩ := d x n
    exact middle s _ j (by omega)
  intro x y g e
  obtain ⟨j,rfl⟩ := d x g
  obtain ⟨k,rfl⟩ := d y e
  rcases le_total j k with t|t
  · exact (dist_up s _ j k t).trans (by omega)
  rw [dist_comm]
  exact (dist_up s _ k j t).trans (by omega)

theorem at_centre (step : Pick (c.opened h) 1 p q) : c.Tight h p q := by
  have each (x y) (a : p x ≠ q x) (b : p y ≠ q y) : x = y := by
    obtain ⟨S,le,f⟩ := step.2.2
    exact Finset.card_le_one.mp le x (f _ a) y (f _ b)
  refine ⟨widen step (by omega),⟨step.2.1,?_⟩,step.2.1,?_⟩
  · by_cases eq : ∀ i, p i = q i
    · exact ⟨pole true,fun i d => (d (eq i)).elim⟩
    push Not at eq
    obtain ⟨x,n⟩ := eq
    exact ⟨x,fun i d => by rw [each x i n d,SimpleGraph.dist_self]; omega⟩
  exact fun x y a b => by rw [each x y a b,SimpleGraph.dist_self]; omega

theorem two_steps (a : Plan c) (i : I) (m : i ∈ c.marked)
    (f : a.swap true i = false) (h : ℕ) :
    ReflTransGen (c.Tight h) (a.paint h) ((a.play true i m).paint h) := by
  have g : (a.start true i m).lift i = false := by
    change a.lift i = false
    cases t : a.lift i with
    | false => rfl
    | true => exact (Bool.noConfusion (f.symm.trans (a.ready i t)))
  apply ReflTransGen.tail _ (at_centre ((a.start true i m).finish_one m (a.started m) g h))
  exact .single (in_column true i (a.lower m f h) (fun x d =>
    (a.which m x d).resolve_right (fun k => Bool.noConfusion k.1)))

theorem tight_steps (c : Circle I) (h : ℕ) (l : List ↥c.marked) (e : l.Nodup) :
    ReflTransGen (c.Tight h) (c.initial.paint h) ((c.stage (fun _ => true) l).paint h) := by
  induction l with
  | nil => rw [empty]
  | cons i l ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp e
    rw [← add]
    exact (ih d).trans (two_steps _ _ i.property (fresh _ l i n) h)

theorem tight_repair (c : Circle I) (h : ℕ) :
    ∃ p, Proper (c.mesh h) p ∧ ReflTransGen (c.Tight h) (c.initial.paint h) p := by
  let l := (Finset.univ : Finset ↥c.marked).toList
  have all (i) : i ∈ l := by simp [l]
  refine ⟨_,paint_all c h (fun _ => true),?_⟩
  rw [← final_stage _ l all]
  exact tight_steps _ _ _ (Finset.nodup_toList _)

end Circle

end
end FourColor.Augment.Local.Port.Vertex.Freeze
