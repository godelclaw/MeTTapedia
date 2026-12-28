import Mettapedia.Combinatorics.WitnessRigidity.SkipLoadPalette

/-!
# Each occupied end is charged only for incident edges in two orientations
-/

namespace Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
open Finset CrossMass CrossRead SkipLaw SkipTrace SkipEdge SkipMask SkipSparse
open scoped Classical

variable {I B : Type*}

noncomputable section

variable {G : I → I → Prop} {A K T V W : Finset I} {p : I × I} {i j : I} {k : ℕ}
variable [Fintype I]
variable {D : B → Finset I} {a c : B}
variable [Fintype B]
variable {x : Bits I} {d : B → Block I} {side : I → Bool} {t : Bool}

omit [Fintype I] [Fintype B] in
theorem private_unique (h : Private d a x i) (h' : Private d c x i) : a = c :=
  h'.2 _ h.1

omit [Fintype I] [Fintype B] in
theorem cross_unique {u v : B} (h : Crossed d a c x p) (h' : Crossed d u v x p) :
    (u,v) = (a,c) ∨ (u,v) = (c,a) := by
  rcases h with ⟨hl,hr⟩|⟨hl,hr⟩ <;> rcases h' with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    simp [private_unique hu hl,private_unique hv hr]

omit [Fintype B] in
theorem active_touch (G : I → I → Prop) (d : B → Block I) (x : Bits I) (a c : B) :
    lit G (arcs G) d a c x ⊆ touches G (univ.filter fun i => x i = true) := by
  intro p hp
  obtain ⟨hh,he⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨(mem_filter.mp hh).1,?_⟩
  simpa using he

theorem active_two (G : I → I → Prop) (d : B → Block I) (x : Bits I) (p : I × I) :
    (univ.filter fun b : B × B => p ∈ lit G (arcs G) d b.1 b.2 x).card ≤ 2 := by
  let S := univ.filter fun b : B × B => p ∈ lit G (arcs G) d b.1 b.2 x
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with he|⟨⟨a,c⟩,hp⟩
  · simp [he]
  have hs : S ⊆ {(a,c),(c,a)} := by
    rintro ⟨u,v⟩ huv
    have hg : Crossed d a c x p :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).2).1).2.1
    have hh : Crossed d u v x p :=
      (mem_filter.mp (mem_filter.mp (mem_filter.mp huv).2).1).2.1
    simpa only [mem_insert,mem_singleton] using cross_unique hg hh
  exact (card_le_card hs).trans ((card_insert_le _ _).trans_eq (by simp))

theorem active_all (hg : Sparse G k) (d : B → Block I) (x : Bits I) :
    (∑ a, ∑ c, (lit G (arcs G) d a c x).card) ≤ 400 * ones x := by
  let f (b : B × B) := lit G (arcs G) d b.1 b.2 x
  let A := univ.filter fun i => x i = true
  have hh := double_count f (touches G A) (fun _ => active_touch _ _ _ _ _)
  rw [Fintype.sum_prod_type] at hh
  have hu := hh.trans_le (sum_le_sum (s := touches G A) (fun p _ => active_two G d x p))
  rw [sum_const,smul_eq_mul] at hu
  refine hu.trans ?_
  have hv := touch_bound hg A
  change _ ≤ 400 * A.card
  omega

end

end Mettapedia.Combinatorics.WitnessRigidity.SkipLoad
