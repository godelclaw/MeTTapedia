import MettapediaFourColor.LocalDisjoint
import MettapediaFourColor.LocalConnectivity
import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalLeast

/-!
A given Tait colouring supplies a terminal state. Orient the
complement of one matching and read the membership of the incoming
edge in the second matching. This direction is useful when comparing
a global witness with a sequence of small edits.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H : SimpleGraph V}

variable [Fintype V] [DecidableRel G.Adj]

/-- At every cubic vertex a proper edge colouring by nonzero Klein
colours uses each of the three colours once. Read any two classes as
full disjoint matching witnesses in the original graph. -/
theorem two_of_tait (g : Geometry G) (a : TaitColorable G) :
    ∃ B K, Full G B ∧ Full G K ∧ ∀ i j, B.Adj i j → ¬K.Adj i j := by
  classical
  obtain ⟨C,c⟩ := a
  let col (e : Sym2 V) : Color := if h : e ∈ G.edgeSet then C ⟨e,h⟩ else 0
  let part (u : Color) : SimpleGraph V := {
    Adj := fun i j => G.Adj i j ∧ col s(i, j) = u
    symm := ⟨fun i j h => ⟨h.1.symm,by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have nz {i j : V} (ij : G.Adj i j) : col s(i, j) ≠ 0 := by
    rw [show col s(i, j) = C ⟨s(i, j),ij⟩ by exact dite_eq_left ij]
    exact c _
  have distinct {i j k : V} (ij : G.Adj i j) (ik : G.Adj i k) (ne : j ≠ k) :
      col s(i, j) ≠ col s(i, k) := by
    simp only [col, dite_eq_left (show s(i, j) ∈ G.edgeSet from ij),
      dite_eq_left (show s(i, k) ∈ G.edgeSet from ik)]
    apply C.valid
    rw [lineGraph_adj_iff_exists]
    exact ⟨fun h => ne (by simpa [ik.ne] using congrArg Subtype.val h),i,by simp,by simp⟩
  have full (u : Color) (z : u ≠ 0) : Full G (part u) := by
    refine ⟨⟨fun _ _ h => h.1,fun i j k l r => Classical.byContradiction
      fun n => distinct l.1 r.1 n (l.2.trans r.2.symm)⟩,?_⟩
    intro i
    obtain ⟨j,k,t,jk,jt,kt,eq⟩ := Finset.card_eq_three.mp
      ((G.card_neighborFinset_eq_degree i).trans
        ((degree_instance_independent i _ _).trans (g.cubic i)))
    have e : G.Adj i j := by rw [← mem_neighborFinset,eq]; simp
    have f : G.Adj i k := by rw [← mem_neighborFinset,eq]; simp
    have h : G.Adj i t := by rw [← mem_neighborFinset,eq]; simp
    by_contra absent
    have miss {v} (m : G.Adj i v) : col s(i, v) ≠ u := fun u => absent ⟨v,m,u⟩
    exact false_of_four_pairwise_distinct_nonzero_colors (nz e) (nz f) (nz h) z
      (distinct e f jk) (distinct e h jt) (miss e) (distinct f h kt) (miss f) (miss h)
  exact ⟨_,_,full red (by decide),full blue (by decide),fun _ _ l r =>
    (by decide : red ≠ blue) (l.2.symm.trans r.2)⟩

theorem state_of_tait (g : Geometry G) (a : TaitColorable G) :
    ∃ b : Actual G, ∀ x, ¬Free b.val.1 x := by
  obtain ⟨_,_,u,v,t⟩ := two_of_tait g a
  obtain ⟨w,h,b⟩ := state_of_disjoint g u v t
  exact ⟨⟨(_,w),h⟩,b⟩

theorem twelve_iff (g : Geometry G) (a : Actual G) :
    (∃ b : Actual G, Walk (Width 12) a b ∧ ∀ x, ¬Free b.val.1 x) ↔ TaitColorable G := by
  classical
  rw [reaches_terminal g a]
  exact ⟨fun ⟨b,t⟩ => terminal
    g.triples b.property t,state_of_tait g⟩

theorem zero_of_tait (g : Geometry G) (a : TaitColorable G) :
    ∃ q, Good G q ∧ deficit G q = 0 := by
  obtain ⟨b,h⟩ := state_of_tait g a
  refine ⟨_,good b.property,Nat.eq_zero_of_le_zero ((minimum b.property).trans ?_)⟩
  simp [rank,h]

end
end FourColor.Augment.Local
