import Mettapedia.Combinatorics.WitnessRigidity.ThreeReadings
import Mettapedia.Combinatorics.WitnessRigidity.BlockReadings

/-!
# Bounded-state support inference below seven quarters

The affine projection can include any prescribed pivot. The first
case admits a forward recurrence on distinct quadratic continuations.
The second case uses a bounded number of literal expansions of ternary
syndrome fibres. The choice of representation precedes any weights.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Syndrome

open QuadraticCut

variable {ι : Type*} [DecidableEq ι] {M : Finset (Finset ι)}
  {S Y H X T x y : Finset ι} {i j : ι} {b : F} {d : ι → F} {q f : Finset ι → F}
variable [Fintype ι] {m n : ℕ}

def DiagramForm (M : Finset (Finset ι)) (S : Finset ι) :=
  CopyBasis M S ∧ ∃ q, DegreeLE q 2 ∧ projection M S = accepted q S ∧
    ∀ X ⊆ S, (continuations q X (S \ X)).card ≤ 6561

def FibreForm (M : Finset (Finset ι)) (S : Finset ι) :=
  ∃ (T : Finset ι) (c : ι → TripleSpace), Reduced M S T c ∧
    (S \ T).card ≤ 6 ∧ (M.image (key c S T)).card ≤ 1728

theorem affine_width (h : DegreeLE q 1) (S : Finset ι) :
    (continuations q X (S \ X)).card ≤ 3 := by
  obtain ⟨b,d,e⟩ := Observation.power_one.mp (Observation.power_id.mpr h)
  have le : (continuations q X (S \ X)).card ≤ (X.powerset.image q).card := by
    apply image_bound
    intro x hx y hy g
    funext z
    have r (t) (ht : t ∈ X.powerset) :
        q (t ∪ z ∩ (S \ X)) = q t + ∑ i ∈ z ∩ (S \ X), d i := by
      have dis : Disjoint t (z ∩ (S \ X)) :=
        sdiff_disjoint.symm.mono (mem_powerset.mp ht) inter_subset_right
      rw [e,e t,sum_union dis,add_assoc]
    rw [r x hx,r y hy,g]
  apply le.trans
  simpa [ZMod.card] using card_le_univ (X.powerset.image q)

theorem outputs (a : AffineProjection f S) : Outputs (models f) S := by
  intro i
  obtain ⟨L,⟨b,d,h⟩,e⟩ := a i
  exact ⟨b,d,fun z hz => (e z (mem_filter.mp hz).2).symm.trans (h _)⟩

theorem inference (p : Pivot f Y) (lt : 4 * weight f < 7 * 2^Y.card) :
    ∃ S, Y ⊆ S ∧ S.card ≤ Y.card + 2 ∧ AffineProjection f S ∧
      (DiagramForm (models f) S ∨ FibreForm (models f) S) := by
  by_cases room : Y.card + 2 ≤ Fintype.card ι
  · obtain ⟨S,sub,sz,a,k,b⟩ := quadratic p room lt
    refine ⟨S,sub,sz.le,a,?_⟩
    by_cases copies : CopyBasis (models f) S
    · refine .inl ⟨copies,_,k,projected_models a,?_⟩
      intro X hx
      apply width sdiff_disjoint.symm k
      rwa [union_sdiff_of_subset hx]
    exact .inr (bounded_branches k (projected_models a) (outputs a) copies sub (pivot_full p) sz.le)
  have k : DegreeLE (projected f univ) 1 :=
    ((p.lower.projected_cost _).mono (by rw [card_univ]; omega)).degree
  have a : AffineProjection f univ :=
    fun i => ⟨_,LinearForm.bit F i,by simp⟩
  have copies : CopyBasis (models f) univ :=
    fun i => ⟨false,.inr ⟨i,mem_univ _,fun _ _ => rfl⟩⟩
  refine ⟨univ,subset_univ _,by rw [card_univ]; omega,a,.inl ⟨copies,_,
    (k.cost.mono (by decide : 1 ≤ 2)).degree,projected_models a,?_⟩⟩
  exact fun _ _ => (affine_width k _).trans (by decide)

theorem degree_inference (h : DegreeLE f n) (size : Fintype.card ι = n+m)
    (pos : 0 < weight f) (lt : 4 * weight f < 7 * 2^m) :
    ∃ S, S.card ≤ m+2 ∧ (DiagramForm (models f) S ∨ FibreForm (models f) S) := by
  have v : Vanishes (twist f) m := by
    simpa only [size,Nat.add_sub_cancel_left] using degree_iff.mp h
  obtain ⟨Y,p⟩ := exists_pivot (weight_pos.mp (show 0 < weight (twist f) by rwa [weight_twist]))
  have sz : Y.card = m := by
    have := p.le v
    by_contra hn
    have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show m+1 ≤ Y.card by omega)
    rw [pow_succ] at he
    have le := p.minimum
    rw [weight_twist] at le
    omega
  have same : models (twist f) = models f := by ext; simp [models,twist_ne]
  obtain ⟨S,_,s,_,t⟩ := inference p (by rwa [weight_twist,sz])
  exact ⟨S,by omega,same ▸ t⟩

omit [Fintype ι] in
theorem restrict_degree (k : DegreeLE q n) (S : Finset ι) :
    DegreeLE (fun x => q (x ∩ S)) n := by
  intro X big
  dsimp only
  by_cases sub : X ⊆ S
  · exact (sum_congr rfl fun x hx => by
      rw [inter_eq_left.mpr ((mem_powerset.mp hx).trans sub)]).trans (k X big)
  obtain ⟨i,hi,miss⟩ := not_subset.mp sub
  rw [← insert_erase hi,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro x hx
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hx) (notMem_erase _ _)),
    insert_inter_of_notMem miss,pow_succ]
  ring

theorem full_degree (k : DegreeLE q n) (m : projection M S = accepted q S)
    (live : M.Nonempty) : ∃ Y ⊆ S, S.card ≤ Y.card+n ∧ Full M Y := by
  obtain ⟨z,hz⟩ := live
  let g (x) := q (x ∩ S)
  have nz : g z ≠ 0 := (mem_filter.mp
    (show z ∩ S ∈ accepted q S from m ▸ (mem_image_of_mem (fun z => z ∩ S) hz :
      z ∩ S ∈ projection M S))).2
  obtain ⟨P,p⟩ := exists_pivot ⟨z,(twist_ne g z).mpr nz⟩
  have le := p.le (degree_iff.mp (restrict_degree k S))
  have := card_union_add_card_inter P S
  have := card_le_univ (P ∪ S)
  refine ⟨P ∩ S,inter_subset_right,by omega,?_⟩
  intro t ht
  obtain ⟨x,hx,e⟩ := (pivot_full p).sub inter_subset_left t ht
  have mem : x ∩ S ∈ projection M S := by
    rw [m]
    exact mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      (twist_ne g x).mp (mem_filter.mp hx).2⟩
  obtain ⟨y,hy,u⟩ := mem_image.mp mem
  change y ∩ S = _ at u
  have eq := congrArg (· ∩ (P ∩ S)) u
  simp only [inter_assoc,inter_eq_right.mpr (inter_subset_right (s₁ := P) (s₂ := S))] at eq
  exact ⟨y,hy,eq.trans e⟩

/-- No density hypothesis is needed in the presence of a genuinely
nonliteral Boolean affine output. -/
theorem affine_outputs (k : DegreeLE q 2) (m : projection M S = accepted q S)
    (out : Outputs M S) (bad : ¬ CopyBasis M S) : FibreForm M S := by
  have live : M.Nonempty := by
    by_contra n
    exact bad (fun _ => ⟨false,.inl (by simp [not_nonempty_iff_eq_empty.mp n])⟩)
  obtain ⟨Y,s,b,full⟩ := full_degree k m live
  exact bounded_branches k m out bad s full b

theorem sparse_inference (k : DegreeLE q 2) (m : projection M S = accepted q S)
    (out : Outputs M S) (b : sparse S q) : DiagramForm M S ∨ FibreForm M S := by
  by_cases good : CopyBasis M S
  · refine .inl ⟨good,q,k,m,?_⟩
    intro X hx
    apply width sdiff_disjoint.symm k
    rwa [union_sdiff_of_subset hx]
  exact .inr (affine_outputs k m out good)

end Syndrome

end Mettapedia.Combinatorics.WitnessRigidity
