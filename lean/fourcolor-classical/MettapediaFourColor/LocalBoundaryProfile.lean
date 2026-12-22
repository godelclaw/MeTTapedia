import MettapediaFourColor.LocalSharedExterior

/-!
# One exterior witness per boundary pattern

For fixed signs on both sides of a switch, the exterior has to carry
both sets of compulsory exterior edges. Among those matchings it
suffices to retain one largest witness for each pattern of free ports.
A larger exterior with more free ports also dominates a smaller one.
-/
namespace FourColor.Augment.Local.Exterior
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [Fintype V] {G H W T M : SimpleGraph V} {p q : V → F2}

/-- A port touches both an editable edge and a frozen edge. -/
def ports (G H : SimpleGraph V) : Finset V :=
  Finset.univ.filter fun x => (∃ y, H.Adj x y) ∧ ∃ z, (G \ H).Adj x z

def pattern (G H W : SimpleGraph V) := (ports G H).filter (Free W)

def candidate (G H : SimpleGraph V) (p q : V → F2) (T : SimpleGraph V) :=
  PairingChange (G \ H) T ∧ req G p \ H ≤ T ∧ req G q \ H ≤ T

omit [Fintype V] in
private theorem outer (a : Admits G H W p) :
    PairingChange (G \ H) W ∧ req G p \ H ≤ W := by
  refine ⟨⟨?_,fun _ _ _ e f => a.1.unique (.inr e) (.inr f)⟩,?_⟩
  · intro x y e
    have d : ((req G p ⊔ W) \ H).Adj x y := a.2.symm ▸ e
    exact ⟨a.1.sub d.1,d.2⟩
  · intro x y e
    rw [← a.2]
    exact ⟨.inl e.1,e.2⟩

private theorem split_size (M H : SimpleGraph V) :
    size M = size (M ⊓ H) + size (M \ H) := by
  unfold size
  refine Eq.trans ?_ (Finset.card_union_of_disjoint ?_)
  swap
  · rw [Finset.disjoint_left]
    rintro ⟨i,j⟩ u v
    simp only [mem_edgeFinset] at u v
    change M.Adj i j ∧ H.Adj i j at u
    change M.Adj i j ∧ ¬ H.Adj i j at v
    exact v.2 u.2
  congr 1
  ext ⟨i,j⟩
  simp only [mem_edgeFinset,Finset.mem_union]
  change M.Adj i j ↔ M.Adj i j ∧ H.Adj i j ∨ M.Adj i j ∧ ¬ H.Adj i j
  tauto

/-- Paste a better exterior onto the very same interior matching. -/
theorem paste (s : State G M p) (e : M \ H = W)
    (t : PairingChange (G \ H) T) (covers : req G p \ H ≤ T)
    (keep : pattern G H W ⊆ pattern G H T) (larger : size W ≤ size T) :
    State G ((M ⊓ H) ⊔ T) p ∧ ((M ⊓ H) ⊔ T) \ H = T ∧
      rank ((M ⊓ H) ⊔ T) ≤ rank M := by
  subst W
  have disj {x y z} (u : (M ⊓ H).Adj x y) (v : T.Adj x z) : False := by
    have f : Free (M \ H) x := by
      intro i a
      exact a.2 ((s.unique u.1 a.1) ▸ u.2)
    have port : x ∈ ports G H :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨y,u.2⟩,z,t.sub v⟩
    exact (Finset.mem_filter.mp (keep (Finset.mem_filter.mpr ⟨port,f⟩))).2 z v
  have a : State G ((M ⊓ H) ⊔ T) p := by
    refine ⟨sup_le (inf_le_left.trans s.sub) (t.sub.trans sdiff_le),?_,?_⟩
    · rintro _ _ _ (u|u) (v|v)
      · exact s.unique u.1 v.1
      · exact (disj u v).elim
      · exact (disj v u).elim
      exact t.unique u v
    intro x y g n w
    by_cases h : H.Adj x y
    · exact n (.inl ⟨forced s ⟨g,w⟩,h⟩)
    exact n (.inr (covers ⟨⟨g,w⟩,h⟩))
  have b : ((M ⊓ H) ⊔ T) \ H = T := by
    ext x y
    exact ⟨fun u => u.1.resolve_left (fun v => u.2 v.2),fun v => ⟨.inr v,(t.sub v).2⟩⟩
  have c : ((M ⊓ H) ⊔ T) ⊓ H = M ⊓ H := by
    ext x y
    exact ⟨fun u => u.1.resolve_right (fun v => (t.sub v).2 u.2),fun v => ⟨.inl v,v.2⟩⟩
  refine ⟨a,b,?_⟩
  have f := count (G := G) (M := M) ⟨s.sub,s.unique⟩
  have g := count (G := G) (M := (M ⊓ H) ⊔ T) ⟨a.sub,a.unique⟩
  rw [split_size M H] at f
  rw [split_size _ H,c,b] at g
  omega

theorem improve (sub : H ≤ G) (a : Admits G H W p)
    (t : PairingChange (G \ H) T) (covers : req G p \ H ≤ T)
    (keep : pattern G H W ⊆ pattern G H T) (larger : size W ≤ size T) :
    Admits G H T p ∧ cost G H T p ≤ cost G H W p := by
  obtain ⟨M,s,e,c⟩ := fill sub a
  obtain ⟨v,f,k⟩ := paste s e t covers keep larger
  exact ⟨restrict v f,(lower v f).trans (k.trans_eq c)⟩

/-- The selected witness depends on the compulsory exterior edges and
the free ports. It is chosen before either rank budget is supplied. -/
def representative (G H : SimpleGraph V) (p q : V → F2) (U : Finset V) :=
  let L := Finset.univ.filter fun W => candidate G H p q W ∧ pattern G H W = U
  if h : L.Nonempty then (L.exists_max_image size h).choose else ⊥

private theorem select (w : candidate G H p q W) :
    let T := representative G H p q (pattern G H W)
    candidate G H p q T ∧ pattern G H T = pattern G H W ∧ size W ≤ size T := by
  let L := Finset.univ.filter fun T => candidate G H p q T ∧ pattern G H T = pattern G H W
  have a : W ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,rfl⟩
  have e : L.Nonempty := ⟨W,a⟩
  have h := (L.exists_max_image size e).choose_spec
  unfold representative
  dsimp only
  split
  · exact ⟨(Finset.mem_filter.mp h.1).2.1,(Finset.mem_filter.mp h.1).2.2,h.2 W a⟩
  · contradiction

/-- At most two choices per port suffice, jointly for all rank bounds. -/
theorem profile_iff (sub : H ≤ G) (l r : ℕ) :
    (∃ M N, State G M p ∧ State G N q ∧ M \ H = N \ H ∧ rank M ≤ l ∧ rank N ≤ r) ↔
    ∃ U ∈ (ports G H).powerset,
      let T := representative G H p q U
      Admits G H T p ∧ Admits G H T q ∧ cost G H T p ≤ l ∧ cost G H T q ≤ r := by
  rw [joint_iff sub]
  constructor
  · rintro ⟨W,a,b,i,j⟩
    obtain ⟨⟨t,c,d⟩,k,n⟩ := select (G := G) (H := H) (p := p) (q := q) (W := W)
      ⟨(outer a).1,(outer a).2,(outer b).2⟩
    obtain ⟨x,u⟩ := improve sub a t c k.ge n
    obtain ⟨y,v⟩ := improve sub b t d k.ge n
    exact ⟨pattern G H W,Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      x,y,u.trans i,v.trans j⟩
  rintro ⟨U,_,h⟩
  exact ⟨_,h⟩

/-- Force both exterior obligations, reserve the specified ports, and
solve one ordinary matching problem on the remaining exterior vertices.
A maximizing matching may leave additional ports free. -/
def reserve (G H : SimpleGraph V) (p q : V → F2) (U : Finset V) :=
  let A := (req G p \ H) ⊔ (req G q \ H)
  A ⊔ optimum (G \ H) (available A \ U)

private theorem add_sizes {A B : SimpleGraph V} (sub : A ≤ B) :
    size B = size A + size (B \ A) := by
  simpa only [inf_eq_right.mpr sub] using split_size B A

/-- The selected matching can be replaced even when there are ties.
The proof uses only feasibility and maximal cardinality. -/
theorem reserve_dominates (w : candidate G H p q W) :
    let T := reserve G H p q (pattern G H W)
    candidate G H p q T ∧ pattern G H W ⊆ pattern G H T ∧ size W ≤ size T := by
  let A := (req G p \ H) ⊔ (req G q \ H)
  let U := pattern G H W
  let B := optimum (G \ H) (available A \ U)
  have sub : A ≤ W := sup_le w.2.1 w.2.2
  have b : Inside (G \ H) (available A \ U) B := inside _ _
  have f {x y} (e : B.Adj x y) : Free A x ∧ x ∉ U := by
    obtain ⟨v,n⟩ := Finset.mem_sdiff.mp (b.2 e)
    exact ⟨(Finset.mem_filter.mp v).2,n⟩
  have old : Inside (G \ H) (available A \ U) (W \ A) := by
    refine ⟨⟨sdiff_le.trans w.1.sub,fun _ _ _ l r => w.1.unique l.1 r.1⟩,?_⟩
    intro x y e
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,?_⟩
    · exact fun z a => e.2 ((w.1.unique (sub a) e.1) ▸ a)
    exact fun h => (Finset.mem_filter.mp h).2 y e.1
  have c : candidate G H p q (A ⊔ B) := by
    refine ⟨⟨sup_le (sub.trans w.1.sub) b.1.sub,?_⟩,
      le_sup_left.trans le_sup_left,le_sup_right.trans le_sup_left⟩
    rintro _ _ _ (u|u) (v|v)
    · exact w.1.unique (sub u) (sub v)
    · exact ((f v).1 _ u).elim
    · exact ((f u).1 _ v).elim
    exact b.1.unique u v
  refine ⟨c,?_,?_⟩
  · intro x h
    obtain ⟨l,r⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨l,?_⟩
    rintro y (a|a)
    · exact r y (sub a)
    exact (f a).2 h
  have rest : (A ⊔ B) \ A = B := by
    ext x y
    exact ⟨fun h => h.1.resolve_left h.2,fun e => ⟨.inr e,(f e).1 y⟩⟩
  change size W ≤ size (A ⊔ B)
  rw [add_sizes sub,add_sizes (show A ≤ A ⊔ B from le_sup_left),rest]
  exact Nat.add_le_add_left (at_most old) _

/-- A reservation and three ordinary matching problems suffice. The
first is shared, and the two interior fillings can then be independent. -/
theorem reserve_iff (sub : H ≤ G) (l r : ℕ) :
    (∃ M N, State G M p ∧ State G N q ∧ M \ H = N \ H ∧ rank M ≤ l ∧ rank N ≤ r) ↔
    ∃ U ∈ (ports G H).powerset,
      let T := reserve G H p q U
      Admits G H T p ∧ Admits G H T q ∧ cost G H T p ≤ l ∧ cost G H T q ≤ r := by
  rw [joint_iff sub]
  constructor
  · rintro ⟨W,a,b,i,j⟩
    obtain ⟨⟨t,c,d⟩,k,n⟩ := reserve_dominates (G := G) (H := H) (p := p) (q := q) (W := W)
      ⟨(outer a).1,(outer a).2,(outer b).2⟩
    obtain ⟨x,u⟩ := improve sub a t c k n
    obtain ⟨y,v⟩ := improve sub b t d k n
    exact ⟨pattern G H W,Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      x,y,u.trans i,v.trans j⟩
  rintro ⟨U,_,h⟩
  exact ⟨_,h⟩

end
end FourColor.Augment.Local.Exterior
