import MettapediaFourColor.LocalPortRegionJoinCircuits

/-!
# Boundary counts for a possible matching obstruction

The boundary of a set counts darts directed out of the set. Sets
in different components can be counted separately. In particular
a cut inside each component gives one cut in the original graph.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24CubicSmallBoundaryCycle GoertzelV24FaceOrbitIncidence
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable
variable {V : Type} [Fintype V] [DecidableEq V] {K : SimpleGraph V} [DecidableRel K.Adj]
  {A B C S W : Finset V} {x y z : V} {w : Fin 6 ↪ V} (g : Geometry K)

def exits (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) :=
  Finset.univ.filter (fun d : K.Dart => d.fst ∈ S ∧ d.snd ∉ S)

def cost (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) := (exits K S).card

@[simp] theorem mem_exits {d : K.Dart} :
    d ∈ exits K S ↔ d.fst ∈ S ∧ d.snd ∉ S := by simp [exits]

theorem as_width : cost K S = Wall.width K (· ∈ S) := by
  let e : ↥(exits K S) ≃ CrossingSideDart K (· ∈ S) :=
    ⟨fun d => ⟨_,mem_exits.mp d.property⟩,fun d => ⟨_,mem_exits.mpr d.property⟩,
      by intro; rfl,by intro; rfl⟩
  simpa only [cost,Wall.width,Fintype.card_coe] using Fintype.card_congr e

theorem flip (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) :
    cost K Sᶜ = cost K S := by
  rw [as_width,as_width,← Wall.width_compl K (· ∈ S)]
  simp only [Finset.mem_compl]

theorem add_le (K : SimpleGraph V) [DecidableRel K.Adj] (A B : Finset V) :
    cost K (A ∪ B) ≤ cost K A + cost K B := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro d
  simp only [mem_exits,Finset.mem_union]
  tauto

omit [Fintype V] [DecidableEq V] [DecidableRel K.Adj] in
def Apart (K : SimpleGraph V) (A B : Finset V) :=
  Disjoint A B ∧ ∀ ⦃i j⦄, i ∈ A → j ∈ B → ¬ K.Adj i j

theorem apart_add (h : Apart K A B) : cost K (A ∪ B) = cost K A + cost K B := by
  have eq : exits K (A ∪ B) = exits K A ∪ exits K B := by
    ext d
    simp only [mem_exits,Finset.mem_union]
    have na := fun a b => h.2 a b d.adj
    have nb := fun b a => h.2 b a d.adj.symm
    tauto
  have off : Disjoint (exits K A) (exits K B) := by
    apply Finset.disjoint_left.mpr
    intro d a b
    exact Finset.disjoint_left.mp h.1 (mem_exits.mp a).1 (mem_exits.mp b).1
  unfold cost
  rw [eq,Finset.card_union_of_disjoint off]

theorem sum_exits (K : SimpleGraph V) [DecidableRel K.Adj] (S : Finset V) :
    cost K S = ∑ i ∈ S, (K.neighborFinset i \ S).card := by
  have eq (i : V) (h : i ∈ S) :
      ((exits K S).filter (fun d => d.fst = i)).card = (K.neighborFinset i \ S).card := by
    refine Finset.card_bij (fun d _ => d.snd) ?_ ?_ ?_
    · intro d u
      rw [Finset.mem_filter,mem_exits] at u
      exact Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (u.2 ▸ d.adj),u.1.2⟩
    · intro a ha b hb t
      apply Dart.ext
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans
        (Finset.mem_filter.mp hb).2.symm) t
    intro j hj
    rw [Finset.mem_sdiff,mem_neighborFinset] at hj
    exact ⟨⟨(i,j),hj.1⟩,Finset.mem_filter.mpr ⟨mem_exits.mpr ⟨h,hj.2⟩,rfl⟩,rfl⟩
  rw [← Finset.sum_congr (rfl : S = S) eq]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun d : K.Dart => d.fst) (fun d h => (mem_exits.mp h).1))

omit [DecidableEq V] in
include g in
theorem degree (i : V) : (K.neighborFinset i).card = 3 :=
  (card_neighborFinset_eq_degree _ _).trans ((degree_instance_independent _ _ _).trans (g.cubic i))

include g in
theorem upper (S : Finset V) : cost K S ≤ 3 * S.card := by
  rw [sum_exits,mul_comm,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ =>
    (Finset.card_le_card Finset.sdiff_subset).trans_eq (degree g i)

include g in
theorem lower (internal : CubicDualInternallySixConnected K) (ne : S.Nonempty)
    (out : 6 ≤ (Sᶜ).card) : min 5 (S.card + 2) ≤ cost K S := by
  rw [as_width]
  by_contra! h
  have count : Wall.side (· ∈ S) = S := by ext; simp
  have rest : Wall.side (fun v => v ∉ S) = Sᶜ := by ext; simp
  have cub : K.IsRegularOfDegree 3 :=
    fun v => (degree_instance_independent v _ _).trans (g.cubic v)
  have cycle := CyclicFiveBoundary.hasCycle_of_boundary_card_lt_card_add_two
    cub (· ∈ S) (by obtain ⟨v,hv⟩ := ne; exact ⟨v,hv⟩)
    (by rw [← Wall.size_side,count]; exact lt_of_lt_of_le h (min_le_right _ _))
  have lo : 5 ≤ Wall.width K (· ∈ S) :=
    CyclicFiveBoundary.five_le_crossing_card cub internal.1 _ cycle
      (by rw [← Wall.size_side,rest]; omega)
  omega

include g in
theorem large (internal : CubicDualInternallySixConnected K)
    (s : 6 ≤ S.card) (out : 6 ≤ (Sᶜ).card) : 6 ≤ cost K S := by
  rw [as_width]
  apply Wall.six g internal
  · simpa [Wall.side] using s
  have rest : Wall.side (fun v => v ∉ S) = Sᶜ := by ext; simp
  rwa [rest]

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Barrier
