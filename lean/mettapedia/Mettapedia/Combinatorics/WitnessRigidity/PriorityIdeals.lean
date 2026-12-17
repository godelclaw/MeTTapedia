import Mettapedia.Combinatorics.WitnessRigidity.PriorityHilbert

/-!
# Realizability and sharpness for prescribed downward solution sets

Every rejected state must contain a rejected face from the monomial
family. Conversely, forbidding every such face in decreasing order
forces retention of the entire rank difference.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace Priority

variable {J : Type*} [Fintype J] [DecidableEq J] {K : Type*} [Field K]
  {A D E : Finset (Finset J)} {x y : Finset J} {k d : ℕ}
variable {I : Type*} [LinearOrder I] {S : Finset I} {B : I → Finset J → Prop}

def Generated (A D E : Finset (Finset J)) :=
  E ⊆ D ∧ ∀ x ∈ D, x ∉ E → ∃ t ∈ A, t ⊆ x ∧ t ∉ E

theorem generated (h : Certifies (space K A) B D S) (d : Downward D) (e : Downward E)
    (eq : solutions B D S = ↑E) : Generated A D E := by
  refine ⟨fun x hx => (show x ∈ solutions B D S by rw [eq]; exact hx).1,?_⟩
  intro x hx bad
  have sub : x.powerset ⊆ D := fun _ h => d hx (mem_powerset.mp h)
  have hc : Certifies (space K A) B x.powerset S := by
    intro i hi y hy b
    obtain ⟨f,hf,ne,ok⟩ := h i hi y (sub hy) b
    exact ⟨f,hf,ne,fun z hz => ok z (sub hz)⟩
  have down : Downward x.powerset :=
    fun _ _ h u => mem_powerset.mpr (u.trans (mem_powerset.mp h))
  have sol : solutions B x.powerset S = ↑(E ∩ x.powerset) := by
    ext z
    unfold solutions
    rw [Set.mem_ofPred_eq]
    simp only [mem_coe,mem_inter]
    have b : z ∈ E ↔ z ∈ D ∧ ∀ i ∈ S, ¬ B i z := by
      change z ∈ (↑E : Set (Finset J)) ↔ z ∈ solutions B D S
      rw [eq]
    rw [b]
    exact ⟨fun a => ⟨⟨sub a.1,a.2⟩,a.1⟩,fun a => ⟨a.2,a.1.2⟩⟩
  have de : Downward (E ∩ x.powerset) := by
    intro a b ha u
    exact mem_inter.mpr ⟨e (mem_inter.mp ha).1 u,down (mem_inter.mp ha).2 u⟩
  have bound := gap_faces hc down de sol 1
  have fail : ∃ i ∈ S, B i x := by
    by_contra! p
    exact bad (show x ∈ (↑E : Set (Finset J)) from eq ▸
      (show x ∈ solutions B D S from ⟨hx,p⟩))
  obtain ⟨i,hi,b⟩ := fail
  obtain ⟨j,f⟩ := exists_first hi (notMem_empty _) b
  have hit : j ∈ core B x.powerset 1 S :=
    mem_core.mpr ⟨x,mem_powerset.mpr (Subset.refl _),∅,by simp,f⟩
  rw [one_mul] at bound
  obtain ⟨t,ht⟩ := card_pos.mp ((card_pos.mpr ⟨j,hit⟩).trans_le bound)
  obtain ⟨a,n⟩ := mem_sdiff.mp ht
  exact ⟨t,(mem_inter.mp a).1,mem_powerset.mp (mem_inter.mp a).2,
    fun b => n (mem_inter.mpr ⟨b,(mem_inter.mp a).2⟩)⟩

omit [DecidableEq J] [Fintype J] in
theorem Chain.force_all (h : Chain B D S) (k : ℕ) {T : Finset (Copies S k)}
    (keep : Preserves (repeated B S k) D k univ T) : T = univ := by
  have a := keep.necessary
  rw [h.replicate k] at a
  exact eq_univ_of_forall (fun _ => a (mem_univ _))

omit [Fintype J] [DecidableEq J] [LinearOrder I] in
theorem repeated_solutions (B : I → Finset J → Prop) (S : Finset I) (D : Set (Finset J))
    (p : 0 < k) : solutions (repeated B S k) D univ = solutions B D S := by
  ext x
  exact and_congr_right (fun _ =>
    ⟨fun h i hi => h (toLex (⟨i,hi⟩,⟨0,p⟩)) (mem_univ _),
     fun h i _ => h _ (ofLex i).1.property⟩)

theorem Generated.solutions (h : Generated A D E) (d : Downward D) (e : Downward E) :
    Priority.solutions forbids D (names ((A ∩ D) \ E)) = ↑E := by
  ext x
  constructor
  · rintro ⟨hx,pass⟩
    by_contra miss
    obtain ⟨t,ht,sub,no⟩ := h.2 x hx miss
    have mem : t ∈ (A ∩ D) \ E := mem_sdiff.mpr ⟨mem_inter.mpr ⟨ht,d hx sub⟩,no⟩
    exact pass (nameOf t) (mem_image_of_mem _ mem) (by rwa [forbids,face_name])
  intro hx
  refine ⟨h.1 hx,fun i hi bad => ?_⟩
  exact (mem_sdiff.mp (face_mem hi)).2 (e hx bad)

/-- The names of the repeated negative monomials. -/
noncomputable abbrev Listed (A D E : Finset (Finset J)) (k : ℕ) :=
  Copies (names ((A ∩ D) \ E)) k

noncomputable def forbidden (A D E : Finset (Finset J)) (k : ℕ) :=
  repeated forbids (names ((A ∩ D) \ E)) k

theorem listed_card :
    Fintype.card (Listed A D E k) = k * ((A ∩ D) \ E).card := by
  simp [Listed,Copies,names_card,mul_comm]

theorem Generated.tight (h : Generated A D E) (d : Downward D) (e : Downward E)
    (p : 0 < k) :
    let b := forbidden A D E k
    Priority.solutions b D univ = ↑E ∧
    ∀ T, Preserves b D k univ T → T.card = k * ((A ∩ D) \ E).card := by
  refine ⟨(repeated_solutions _ _ _ p).trans (h.solutions d e),?_⟩
  intro T keep
  have chain := face_chain (A := (A ∩ D) \ E) (sdiff_subset.trans inter_subset_right)
  exact (chain.forced k keep).trans (congrArg (k * ·) names_card)

theorem forbidden_certifies (K : Type*) [Field K] :
    Certifies (space K A) (forbidden A D E k) D univ := by
  intro i _ x hx b
  exact face_certifies (E := (A ∩ D) \ E)
    (sdiff_subset.trans inter_subset_left) _ (ofLex i).1.property x hx b

end Priority

end Mettapedia.Combinatorics.WitnessRigidity
