import Mettapedia.Combinatorics.WitnessRigidity.Tribes

/-!
# Three exact costs on the same union of subcubes

Mixing signs permits a much smaller expansion. Here both the
cover and signed lower bounds hold on every Tribes predicate,
including the restriction fibers constructed earlier.
-/

open Finset
namespace Mettapedia.Combinatorics.WitnessRigidity

namespace DeMorgan

namespace Diagram

variable {K : Type*} [Field K]
  {m n s : ℕ} {u : ℤ → K} {i j : ℤ}
variable {D E : Diagram} {P Q : D.Out → Prop} {R : E.Out → Prop} {a : Bool}

theorem distinct_point (t : Formula D) (x : D.Out) (r : 0 < D.n) :
    ∃ y : D.Out, y ≠ x := by
  obtain ⟨I,w,y,c,h⟩ := neighbors t x
  rw [← c] at r
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp r
  exact ⟨_,h.outside i⟩

theorem point_cross (t : Formula D) (x : D.Out) (r : 2 ≤ D.n) :
    ∃ f : Bool → Bool → D.Out, D.Cross f ∧ ∀ i j, f i j = x ↔ i = false ∧ j = false := by
  induction t with
  | inner s => simp [inner] at r
  | outer s => simp [outer] at r
  | @node a D E t v ih ik =>
    obtain ⟨x,z⟩ := x
    change 2 ≤ D.n+E.n at r
    by_cases h : 2 ≤ D.n
    · obtain ⟨f,h,e⟩ := ih x h
      exact ⟨_,h.prod (Cross.left v fun _ => z) a,by simp [node,e]⟩
    by_cases g : 2 ≤ E.n
    · obtain ⟨f,g,e⟩ := ik z g
      exact ⟨_,(Cross.right t fun _ => x).prod g a,by simp [node,e]⟩
    obtain ⟨y,d⟩ := distinct_point t x (by omega)
    obtain ⟨w,e⟩ := distinct_point v z (by omega)
    refine ⟨_,(Cross.left t fun b : Bool => if b then y else x).prod
      (Cross.right v fun b => if b then w else z) a,?_⟩
    rintro (_|_) (_|_) <;> simp [node,d,e]

theorem Tribes.rank_with_zero (h : D.Tribes m P s) (r : 2 ≤ m) (K : Type*) [Field K] :
    ∃ (I : Type) (_ : Fintype I) (f : I → I → D.Out), Fintype.card I = 2^s ∧ D.Cross f ∧
      Independent K (fun x y => ¬P (f x y)) ∧ ∃ i, (∀ j, ¬P (f i j)) ∧ ∀ j, ¬P (f j i) := by
  induction h with
  | @one D t e x =>
    obtain ⟨f,c,v⟩ := point_cross t x (r.trans e.ge)
    refine ⟨Bool,inferInstance,f,by simp,c,?_,true,by simp [v]⟩
    intro g l i
    have a := l false
    have b := l true
    simp [flag,v] at a b
    cases i
    · simpa [a] using b
    exact a
  | union a _ _ l v =>
    obtain ⟨I,w,f,i,c,r,x,h,b⟩ := l
    obtain ⟨J,u,g,j,d,k,y,z,p⟩ := v
    refine ⟨I × J,inferInstance,_,?_,(c.map Prod.fst Prod.fst).prod
      (d.map Prod.snd Prod.snd) a,?_,(x,y),fun j => not_or.mpr ⟨h _,z _⟩,fun j => not_or.mpr ⟨b _,p _⟩⟩
    · rw [Fintype.card_prod,i,j,pow_add]
    simp only [not_or]
    exact r.prod k

theorem Tribes.rank (h : D.Tribes m P s) (r : 2 ≤ m) (K : Type*) [Field K] :
    ∃ (I : Type) (_ : Fintype I) (f : I → I → D.Out), Fintype.card I = 2^s ∧ D.Cross f ∧
      Independent K (fun x y => ¬P (f x y)) := by
  obtain ⟨I,w,f,i,c,v,_⟩ := h.rank_with_zero r K
  exact ⟨I,w,f,i,c,v⟩

theorem Tribes.small (h : D.Tribes m P s) (K : Type*) [CommRing K] :
    D.Small K P s (2^s-1) := by
  induction h with
  | one _ _ x => exact (Basic.small ⟨_,.point x⟩ K)
  | union a l r ih ik =>
    obtain ⟨_,v,_⟩ := l.probe ℚ
    obtain ⟨_,w,_⟩ := r.probe ℚ
    exact (ih.cylinders v.tree w.tree ik a).weaken le_rfl (sum_signed _ _)

theorem Tribes.span_iff (h : D.Tribes m P s) (r : 2 ≤ m) :
    D.Expansion K (fun w => flag K (P w)) n ↔ 2^s-1 ≤ n := by
  obtain ⟨I,w,f,c,g,e⟩ := h.rank r K
  rw [← c]
  exact ⟨g.lower e,fun q => (h.small K).linear.weaken (by rwa [c] at q)⟩

theorem Tribes.summary (h : D.Tribes m P s) (r : 2 ≤ m) {x y : K} (ne : x ≠ y) :
    D.Summary x y (fun w => flag K (P w)) n ↔ 2^s-1 ≤ n := by
  obtain ⟨_,v,_⟩ := h.probe ℚ
  exact (summary_iff v.tree ne).trans (h.span_iff r)

theorem Tribes.private_points (h : D.Tribes m P s) (r : 0 < m) :
    ∃ (I : Type) (_ : Fintype I) (x : D.Out) (y : I → D.Out),
      Fintype.card I = s ∧ D.Spokes x y ∧ ¬P x ∧ ∀ i, P (y i) := by
  induction h with
  | one t e x =>
    obtain ⟨z,g⟩ := distinct_point t x (by omega)
    exact ⟨Unit,inferInstance,z,fun _ => x,by simp,
      ⟨fun _ => g.symm,fun _ _ h => (h rfl).elim⟩,g,fun _ => rfl⟩
  | @union D E P R i j a u v l z =>
    obtain ⟨_,x,_⟩ := u.probe ℚ
    obtain ⟨_,y,_⟩ := v.probe ℚ
    obtain ⟨I,w,b,f,c,d,e,g⟩ := l
    obtain ⟨J,t,k,h,r,s,m,n⟩ := z
    refine ⟨I ⊕ J,inferInstance,_,_,?_,d.join s x.tree y.tree a,not_or.mpr ⟨e,m⟩,?_⟩
    · rw [Fintype.card_sum,c,r]
    rintro (p|q)
    · exact .inl (g p)
    exact .inr (n q)

theorem Tribes.cover_iff (h : D.Tribes m P s) (r : 0 < m) : D.Cover P n ↔ s ≤ n := by
  refine ⟨?_,(h.small ℤ).cover.weaken⟩
  rintro ⟨J,t,S,l,b,e⟩
  obtain ⟨I,w,x,y,c,d,v,g⟩ := h.private_points r
  choose f hf using fun i => (e _).mp (g i)
  rw [← c]
  apply le_trans (Fintype.card_le_of_injective f _) l
  intro i j k
  have a := hf i
  rw [k] at a
  exact d.separate (b _) (fun h => v ((e _).mpr ⟨_,h⟩)) a (hf j)

end Diagram

end DeMorgan

end Mettapedia.Combinatorics.WitnessRigidity
