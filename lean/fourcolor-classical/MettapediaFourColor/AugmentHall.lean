import MettapediaFourColor.AugmentPaired

/-!
# Exact neighbourhood test for a change of signs

Fix the new signs first. Every same-sign edge is compulsory. On the
remaining vertices use Hall with d spare targets. An assignment of real
targets need not be symmetric. Keeping the larger of its two orientations
covers at least as many vertices as there were real assignments.
-/
namespace FourColor.Augment
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G M : SimpleGraph V} {q : V → F2}

def loose (G : SimpleGraph V) (q : V → F2) :=
  Finset.univ.filter (Free (Layer.horizontal G q))

def neighbours (G : SimpleGraph V) (q : V → F2) (S : Finset V) :=
  (loose G q).filter fun y => ∃ x ∈ S, G.Adj x y

def Budget (G : SimpleGraph V) (q : V → F2) (d : ℕ) :=
  PairingChange G (Layer.horizontal G q) ∧
  ∀ S ⊆ loose G q, S.card ≤ (neighbours G q S).card + d

omit [Fintype V] in
private theorem compulsory (s : State G M q) : Layer.horizontal G q ≤ M :=
  fun _ _ e => Classical.byContradiction fun h => s.signs e.1 h e.2

private theorem member {x : V} :
    x ∈ loose G q ↔ Free (Layer.horizontal G q) x := by simp [loose]

theorem necessary (s : State G M q) : Budget G q (rank M) := by
  classical
  have inc := compulsory s
  refine ⟨⟨fun _ _ h => h.1,fun _ _ _ a b => s.unique (inc a) (inc b)⟩,?_⟩
  intro S sub
  have mates (x : V) : ∃ y, Free M x ∨ M.Adj x y := by
    by_cases h : Free M x
    · exact ⟨x, .inl h⟩
    exact (not_forall_not.mp h).imp fun _ k => .inr k
  choose t mt using mates
  have first : (S.filter (Free M)).card ≤ rank M :=
    Finset.card_le_card fun x h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩
  have second : (S.filter (fun x => ¬Free M x)).card ≤ (neighbours G q S).card := by
    have m (x) (h : x ∈ S.filter (fun y => ¬ Free M y)) : M.Adj x (t x) :=
      (mt x).resolve_left (Finset.mem_filter.mp h).2
    apply Finset.card_le_card_of_injOn t
    · intro x h
      have e := m x h
      have k := (Finset.mem_filter.mp h).1
      refine Finset.mem_filter.mpr ⟨member.mpr ?_,x,k,s.sub e⟩
      intro y a
      have eq := s.unique e.symm (inc a)
      exact member.mp (sub k) _ (eq.symm ▸ a.symm)
    intro x h y k eq
    exact s.unique (m x h).symm (eq.symm ▸ (m y k).symm)
  have := Finset.card_filter_add_card_filter_not (s := S) (Free M)
  omega

/-- An injective assignment of actual neighbours on all but d loose
vertices. The direction of each assignment matters until the last step. -/
private theorem assignments {d} (h : Budget G q d) :
    ∃ (A : Finset V) (t : V → V), A ⊆ loose G q ∧ (loose G q).card ≤ A.card + d ∧
      Set.InjOn t A ∧ ∀ x ∈ A, t x ∈ loose G q ∧ G.Adj x (t x) := by
  classical
  let L := loose G q
  let R (x : ↥L) : V ⊕ Fin d → Prop
    | .inl y => y ∈ L ∧ G.Adj x y
    | .inr _ => True
  have hall (B : Finset ↥L) : B.card ≤
      (Finset.univ.filter fun y => ∃ x ∈ B, R x y).card := by
    by_cases z : B.Nonempty
    · let S := B.image (fun x => x.val)
      have sub : S ⊆ L := by
        intro x hx
        obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hx
        exact u.property
      have eq : S.card = B.card := Finset.card_image_of_injective B Subtype.val_injective
      have k : (neighbours G q S).disjSum (Finset.univ : Finset (Fin d)) ⊆
          Finset.univ.filter fun y => ∃ x ∈ B, R x y := by
        rintro (y|i) hy
        · have e : y ∈ neighbours G q S := by simpa using hy
          obtain ⟨yl,x,hx,a⟩ := Finset.mem_filter.mp e
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,yl,a⟩
        obtain ⟨u,hu⟩ := z
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,hu,trivial⟩
      have low := Finset.card_le_card k
      rw [Finset.card_disjSum,Finset.card_univ,Fintype.card_fin] at low
      exact eq ▸ (h.2 S sub).trans low
    simp [Finset.not_nonempty_iff_eq_empty.mp z]
  obtain ⟨f,inj,valid⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  let F (x : V) := if hx : x ∈ L then f ⟨x,hx⟩ else Sum.inl x
  have faithful : Set.InjOn F L := by
    intro x hx y hy k
    simp only [F,dite_eq_left (show x ∈ L from hx),dite_eq_left (show y ∈ L from hy)] at k
    exact congrArg Subtype.val (inj k)
  let A := L.filter fun x => (F x).isLeft
  let t (x : V) := (F x).elim id (fun _ => x)
  have sub : A ⊆ L := Finset.filter_subset _ _
  have real (x) (hx : x ∈ A) : F x = .inl (t x) := by
    have := (Finset.mem_filter.mp hx).2
    cases e : F x <;> simp_all only [t,Sum.isLeft,Sum.elim_inl,id_eq,Bool.false_eq_true]
  refine ⟨A,t,sub,?_,?_,?_⟩
  · have img : L.image F ⊆ (A.image t).disjSum (Finset.univ : Finset (Fin d)) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
      cases e : F x with
      | inl y =>
        have a : x ∈ A := Finset.mem_filter.mpr ⟨hx,by simp [e]⟩
        have eq := Sum.inl.inj ((real x a).symm.trans e)
        simpa using (Finset.mem_image.mpr ⟨x,a,eq⟩ : y ∈ A.image t)
      | inr i => simp
    have low := Finset.card_le_card img
    rw [Finset.card_image_iff.mpr faithful,Finset.card_disjSum,Finset.card_univ,
      Fintype.card_fin] at low
    exact low.trans (Nat.add_le_add_right Finset.card_image_le _)
  · intro x h y k eq
    exact faithful (sub h) (sub k) (by rw [real x h,real y k,eq])
  intro x hx
  have ok : R ⟨x,sub hx⟩ (F x) := by simpa [F,sub hx] using valid ⟨x,sub hx⟩
  rw [real x hx] at ok
  exact ok
theorem sufficient {d} (h : Budget G q d) : ∃ M, State G M q ∧ rank M ≤ d := by
  classical
  let J := Layer.horizontal G q
  have base : State G J q := ⟨h.1.sub,h.1.unique,fun _ _ g k eq => k ⟨g,eq⟩⟩
  obtain ⟨A,t,sub,large,inj,edge⟩ := assignments h
  have pick : ∃ B : Finset V, B ⊆ A ∧ A.card ≤ B.card + B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, q x = q y := by
    let B := A.filter fun x => q x = 0
    let C := A.filter fun x => ¬q x = 0
    have size : B.card + C.card = A.card :=
      Finset.card_filter_add_card_filter_not (s := A) (fun x => q x = 0)
    by_cases k : B.card < C.card
    · have bit : ∀ a b : F2, a ≠ 0 → b ≠ 0 → a = b := by decide +kernel
      exact ⟨C,Finset.filter_subset _ _,by omega,fun x a y b =>
        bit _ _ (Finset.mem_filter.mp a).2 (Finset.mem_filter.mp b).2⟩
    exact ⟨B,Finset.filter_subset _ _,by omega,fun x a y b =>
      (Finset.mem_filter.mp a).2.trans (Finset.mem_filter.mp b).2.symm⟩
  obtain ⟨B,small,size,fixed⟩ := pick
  have l (x) (a : x ∈ B) : Free J x := member.mp (sub (small a))
  have r (x) (a : x ∈ B) : Free J (t x) := member.mp (edge _ (small a)).1
  have apart (x) (a : x ∈ B) (y) (b : y ∈ B) : x ≠ t y := by
    intro eq
    exact l y b _ ⟨(edge _ (small b)).2,(fixed y b x a).trans (congrArg q eq)⟩
  by_cases z : B.Nonempty
  · obtain ⟨x,hx⟩ := z
    let batch : Batch G J ↥B := {
      l := Subtype.val
      r := fun v => t v
      left := Subtype.val_injective
      right := fun i j eq => Subtype.ext (inj (small i.property) (small j.property) eq)
      apart := fun i j => apart _ i.property _ j.property
      edge := fun i => (edge i (small i.property)).2
      closed := fun i y e => (e.elim (l i i.property y) (r i i.property y)).elim
      first := ⟨⟨x,hx⟩,.inl (l x hx)⟩ }
    have new := batch.repair base (fun _ => 0) (fun _ _ _ _ bad => (bad rfl).elim) (by
      rintro u v ⟨i,e|e⟩ m
      · exact (l i i.property v ((show i.val = u from e).symm ▸ m)).elim
      exact (r i i.property v ((show t i.val = u from e).symm ▸ m)).elim)
    refine ⟨batch.result,by simpa using new,?_⟩
    have dis : Disjoint B (B.image t) := by
      rw [Finset.disjoint_left]
      intro x a b
      obtain ⟨y,hb,eq⟩ := Finset.mem_image.mp b
      exact apart x a y hb eq.symm
    have card : (B.image t).card = B.card :=
      Finset.card_image_iff.mpr (fun _ a _ b => inj (small a) (small b))
    have cover : B ∪ B.image t ⊆ loose G q := by
      intro v a
      rcases Finset.mem_union.mp a with b|b
      · exact sub (small b)
      obtain ⟨y,hb,rfl⟩ := Finset.mem_image.mp b
      exact (edge _ (small hb)).1
    have bound : Finset.univ.filter (Free batch.result) ⊆ loose G q \ (B ∪ B.image t) := by
      intro v a
      have f := (batch.free_iff v).mp (Finset.mem_filter.mp a).2
      refine Finset.mem_sdiff.mpr ⟨member.mpr f.1,fun k => f.2 ?_⟩
      rcases Finset.mem_union.mp k with b|b
      · exact ⟨⟨v,b⟩,.inl rfl⟩
      obtain ⟨y,hb,rfl⟩ := Finset.mem_image.mp b
      exact ⟨⟨y,hb⟩,.inr rfl⟩
    have low := Finset.card_le_card bound
    rw [Finset.card_sdiff_of_subset cover,Finset.card_union_of_disjoint dis,card] at low
    unfold rank
    omega
  have empty : B.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp z)
  refine ⟨J,base,?_⟩
  change (loose G q).card ≤ d
  omega

theorem exact_budget {d} : Budget G q d ↔ ∃ M, State G M q ∧ rank M ≤ d := by
  refine ⟨sufficient,?_⟩
  rintro ⟨M,s,h⟩
  exact ⟨(necessary s).1,fun S sub =>
    (necessary s).2 S sub |>.trans (Nat.add_le_add_left h _)⟩

theorem signs_improve (s : State G M q) (r : V → F2) :
    (∃ d, d < rank M ∧ Budget G r d) ↔
    ∃ N, State G N r ∧ Compatible G M N q ∧ rank N < rank M := by
  constructor
  · rintro ⟨d,h,b⟩
    obtain ⟨N,t,k⟩ := sufficient b
    exact ⟨N,t,(exact_repair s ⟨t.sub,t.unique⟩).mpr ⟨r,t⟩,k.trans_lt h⟩
  rintro ⟨N,t,_,h⟩
  exact ⟨_,h,necessary t⟩

end
end FourColor.Augment
