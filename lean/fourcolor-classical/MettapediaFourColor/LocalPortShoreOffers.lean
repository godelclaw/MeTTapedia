import MettapediaFourColor.LocalPortShoreOmission

/-!
# Count all gates offered by one side at a specified matching mask
-/
namespace FourColor.Augment.Local.Port.Height
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Shore
open Fence Dual.Moment.Phase.Region.Splice.Barrier
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {G M B H : SimpleGraph V} [DecidableRel G.Adj]
  {p : V → F2} {a : F2} {R S D : Finset V} {x y : V}

def red (H : SimpleGraph V) (R : Finset V) := R.filter (Carries H R)

omit [Fintype V] [DecidableEq V] in
theorem red_iff : x ∈ red H R ↔ Carries H R x :=
  ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨h.1,h⟩⟩

omit [Fintype V] [DecidableEq V] in
theorem closed_red (H : SimpleGraph V) (R : Finset V) : Sealed H R (red H R) := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro i j e h k
  have c := red_iff.mp h
  exact red_iff.mpr ⟨k,fun S t => (c.2 S t).trans
    ⟨fun m => t.2 e m k,fun m => t.2 e.symm m c.1⟩⟩

theorem two_ports (g : Geometry G) (b : Full G B) (v : Carries (G \ B) R x)
    (e : (G \ B).Adj x y) (m : y ∉ R) :
    2 ≤ ports (G \ B) (red (G \ B) R) := by
  obtain ⟨k,h⟩ := split (G \ B) (red (G \ B) R)
  rw [two g b] at h
  have ne : ports (G \ B) (red (G \ B) R) ≠ 0 := fun u =>
    m ((closed_red _ _).1 ((no_ports _ _).mp u e (red_iff.mpr v)))
  omega

/-- B supplies a crossing mask. It need not agree with the interior of a half. -/
def offers (G B : SimpleGraph V) (R : Finset V) :=
  (exits (G \ B) R).filter fun d => ∃ H, Half G H R ∧ Agree H B R ∧
    Carries (G \ H) R d.fst

omit [DecidableRel G.Adj] in
theorem offers_iff {d : (G \ B).Dart} :
    d ∈ offers G B R ↔ (d.fst ∈ R ∧ d.snd ∉ R) ∧
      ∃ H, Half G H R ∧ Agree H B R ∧ Carries (G \ H) R d.fst := by
  exact Finset.mem_filter.trans (and_congr mem_exits Iff.rfl)

omit [DecidableRel G.Adj] in
theorem retains (b : Full G B) (u : Half G H R) (k : Agree H B R) :
    ∃ K, Full G K ∧ Agree K B R ∧ Rows K H R ∧ Rows K B Rᶜ := by
  obtain ⟨K,f,l,right⟩ := glue u (project b _) k
  exact ⟨K,f,fun _ _ i j => (l i).trans (k i j),l,right⟩

omit [DecidableRel G.Adj] in
theorem size_lower (b : Full G H) (k : Agree H B R) :
    ports (G \ H) (red (G \ H) R) ≤ (offers G B R).card := by
  let T := G \ H
  let S := red T R
  let A := exits T S
  have out {d : T.Dart} (m : d ∈ A) : d.fst ∈ R ∧ d.snd ∉ R := by
    obtain ⟨u,v⟩ := mem_exits.mp m
    exact ⟨(closed_red _ _).1 u,fun z => v ((closed_red _ _).2 d.adj u z)⟩
  let j : ∀ d ∈ A, (G \ B).Dart := fun d m =>
    ⟨d.toProd,d.adj.1,fun v => d.adj.2 ((k (out m).1 (out m).2).mpr v)⟩
  rw [price T S]
  change A.card ≤ _
  by_cases z : A.Nonempty
  · obtain ⟨i,m⟩ := z
    let f (d : T.Dart) := if h : d ∈ A then j d h else j i m
    have eval (d) (h : d ∈ A) : f d = j d h := dite_eq_left h
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro d h
      rw [eval d h]
      exact offers_iff.mpr ⟨out h,H,project b _,k,red_iff.mp (mem_exits.mp h).1⟩
    intro d h e n a
    change f d = f e at a
    rw [eval d h,eval e n] at a
    exact Dart.ext _ _ (congrArg (fun t : (G \ B).Dart => t.toProd) a)
  rw [Finset.not_nonempty_iff_eq_empty.mp z,Finset.card_empty]
  exact Nat.zero_le _

theorem plural (g : Geometry G) (b : Full G B) (u : (offers G B R).Nonempty) :
    2 ≤ (offers G B R).card := by
  obtain ⟨d,m⟩ := u
  obtain ⟨⟨i,j⟩,H,h,k,c⟩ := offers_iff.mp m
  obtain ⟨K,f,v,l,_⟩ := retains b h k
  have e : (G \ K).Adj d.fst d.snd :=
    ⟨d.adj.1,fun w => d.adj.2 ((v i j).mp w)⟩
  exact (two_ports g f (rows_carry l c) e j).trans (size_lower f v)

end Shore

end
end FourColor.Augment.Local.Port.Height
