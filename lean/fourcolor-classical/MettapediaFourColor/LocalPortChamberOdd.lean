import MettapediaFourColor.LocalPortChamberTight

/-!
# Every intermediate low bit has a mixed odd walk

Choose one representative in each component and use path parity.
This gives a two-colouring unless there is an odd closed walk. In
a mixture of two viable layers each such walk must use vertices
from both changes, in opposite directions.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
open Crown (ink)
variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {z : Fin 6 → W}
  {b c : W → F2} {i j : W}


variable {d : W → F2}

theorem odd_walk (bad : ¬Viable H d) :
    ∃ i, ∃ t : (graph H d).Walk i i, t.length % 2 = 1 := by
  let G := graph H d
  let root (x : W) := (G.connectedComponentMk x).out
  have connect (x) : G.Reachable x (root x) :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq.symm
  let walk (x) : G.Walk x (root x) := Classical.choice (connect x)
  let tag (x) : F2 := if (walk x).length % 2 = 0 then 0 else 1
  by_contra no
  apply bad
  refine viable_iff.mpr ⟨tag,fun x y e eq => ?_⟩
  have a : root y = root x :=
    congrArg (fun t : G.ConnectedComponent => t.out) (ConnectedComponent.sound e.symm.reachable)
  obtain ⟨u,h⟩ : ∃ t : G.Walk y (root x), t.length = (walk y).length := by
    exact ⟨(walk y).copy rfl a,by simp⟩
  let c : G.Walk x x := .cons e (u.append (walk x).reverse)
  apply no
  refine ⟨x,c,?_⟩
  simp only [c,Walk.length_cons,Walk.length_append,Walk.length_reverse,h]
  unfold tag at eq
  split_ifs at eq <;> first | contradiction | omega

theorem support_same {x y : W} (t : (graph H d).Walk x y) :
    ∀ v ∈ t.support, d v = d x := by
  induction t with
  | nil => simp
  | cons e _ ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl|a
    · rfl
    exact (ih v a).trans e.2.symm

private theorem parity {x y : W} (t : (graph H d).Walk x y) (a : W → F2)
    (ok : ∀ ⦃u v⦄, (graph H b).Adj u v → a u ≠ a v)
    (agree : ∀ u ∈ t.support, d u = b u) :
    t.length % 2 = 0 ↔ a x = a y := by
  induction t with
  | nil => simp
  | @cons i j k e t ih =>
    have diff : a i ≠ a j := ok ⟨e.1,(agree i (by simp)).symm.trans
      (e.2.trans (agree j (by simp [t.start_mem_support])))⟩
    have later := ih (fun v h => agree v (List.mem_cons_of_mem _ h))
    rw [Walk.length_cons,show (t.length + 1) % 2 = 0 ↔ ¬t.length % 2 = 0 by omega,later]
    exact (show ∀ x y z : F2, x ≠ y → (¬y = z ↔ x = z) by decide +kernel) _ _ _ diff

theorem must_use {x} (t : (graph H d).Walk x x) (odd : t.length % 2 = 1)
    (v : Viable H b) : ∃ y ∈ t.support, d y ≠ b y := by
  obtain ⟨a,h⟩ := viable_iff.mp v
  by_contra! no
  have eq := (parity t a h no).mpr rfl
  omega

theorem Tight.mixed (l : Tight H z b c) (w : Between b c d)
    (x : d ≠ b) (y : d ≠ c) :
    ∃ i, ∃ t : (graph H d).Walk i i, t.length % 2 = 1 ∧
      ∃ u ∈ t.support, ∃ v ∈ t.support, d u = c u ∧ d v = b v ∧
        b u ≠ c u ∧ b v ≠ c v ∧ b u ≠ b v := by
  obtain ⟨i,t,odd⟩ := odd_walk (H := H) (d := d) (fun h => (l.jump d w h).elim x y)
  obtain ⟨u,s,m⟩ := must_use t odd l.left.1
  obtain ⟨v,r,n⟩ := must_use t odd l.right.1
  have h := (w u).resolve_left m
  have k := (w v).resolve_right n
  exact ⟨i,t,odd,u,s,v,r,h,k,by rwa [← h,ne_comm],by rwa [← k],
    fun eq => m ((support_same t u s).trans
      ((support_same t v r).symm.trans (k.trans eq.symm)))⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.Layer
