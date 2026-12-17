import MettapediaFourColor.LocalCubeCut

/-!
# A maximum cut that admits no change of fewer than six edges

A split of the corner signs on a pair of wires demands one new match.
The first such demand on each square displaces its middle edge. The
eight-corner bound settles all choices of signs at once.
-/
namespace FourColor.Augment.Local.Dod
open SimpleGraph Mettapedia.GraphTheory.FourColor TwoCellCycleObstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false

def seed : V → F2 := fun i => if i ∈ corners then 0 else 1

abbrev start := req graph seed

theorem upper (q : V → F2) (W : List (V × V)) (k : W.length = 6)
    (test : ∀ z ∈ cables, q z.1 = q z.2 → edge z ∈ W.map edge) :
    Peak graph q := by
  have sub : edges graph q ⊆ (W.map edge).toFinset := by
    intro z h
    induction z using Sym2.inductionOn with
    | _ i j =>
      have t := Local.mem.mp h
      obtain ⟨w,r,e⟩ := List.mem_map.mp (listed _ _ t.1)
      apply List.mem_toFinset.mpr
      rw [← e]
      apply test w r
      change s(w.1, w.2) = s(i, j) at e
      rcases Sym2.eq_iff.mp e with ⟨a,b⟩|⟨a,b⟩
      · exact (congrArg q a).trans (t.2.trans (congrArg q b.symm))
      exact (congrArg q a).trans (t.2.symm.trans (congrArg q b.symm))
  intro r
  have n := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [List.length_map,k] at n
  exact n.trans (min_edges r)

theorem peak : Peak graph seed :=
  upper seed [(1,2),(4,5),(7,14),(9,10),(12,16),(18,19)] rfl (by decide +kernel)

theorem seed_tile : ∀ u ∈ tiles,
    u.a ∈ corners ∧ u.b ∈ corners ∧ u.c ∈ corners ∧ u.d ∈ corners ∧
    u.x ∉ corners ∧ u.y ∉ corners := by decide +kernel

theorem middle (u : Tile) (h : u ∈ tiles) :
    start.Adj u.x u.y ∧ ¬start.Adj u.a u.x ∧ ¬start.Adj u.b u.x ∧
    ¬start.Adj u.c u.y ∧ ¬start.Adj u.d u.y := by
  obtain ⟨a,b,c,d,x,y⟩ := seed_tile _ h
  have n : ∀ i j : V, i ∈ corners → j ∉ corners → ¬start.Adj i j := by
    intro i j m l e
    have := e.2
    simp [seed,m,l] at this
  exact ⟨⟨(real _ h).2.2.2.2.1,by simp [seed,x,y]⟩,n _ _ a x,n _ _ b x,n _ _ c y,n _ _ d y⟩

variable {N : SimpleGraph V} {q : V → F2} {E : Finset (Sym2 V)}

theorem arm (t : State graph N q)
    (hold : ∀ i j, Change start N i j → s(i, j) ∈ E)
    {a b x y : V} (f : graph.Adj a x) (g : graph.Adj b x)
    (ax : ¬start.Adj a x) (bx : ¬start.Adj b x) (xy : start.Adj x y)
    (r : a ≠ y) (s : b ≠ y) :
    split (q a) (q b) ≤ index E a x + index E b x ∧
    (q a ≠ q b → s(x, y) ∈ E) := by
  by_cases k : q a = q b
  · simp [k,split]
  have e : N.Adj a x ∨ N.Adj b x := by
    by_contra! h
    have p : ∀ i j k : F2, i ≠ k → j ≠ k → i = j := by decide
    exact k (p _ _ _ (t.signs f h.1) (t.signs g h.2))
  rcases e with e|e
  · have m := hold a x (.inr ⟨e,ax⟩)
    exact ⟨by simp [index,m,split,k],fun _ =>
      hold x y (.inl ⟨xy,fun l => r (t.unique e.symm l)⟩)⟩
  have m := hold b x (.inr ⟨e,bx⟩)
  exact ⟨by simp [index,m,split,k],fun _ =>
    hold x y (.inl ⟨xy,fun l => s (t.unique e.symm l)⟩)⟩

theorem losses (t : State graph N q)
    (hold : ∀ i j, Change start N i j → s(i, j) ∈ E) :
    total (charge q loss) ≤ E.card := by
  refine (mono ?_).trans (bill E)
  intro u h
  obtain ⟨a,b,c,d,_,_,_,r,s,t',v⟩ := real u h
  obtain ⟨e,f,g,i,j⟩ := middle u h
  obtain ⟨p,m⟩ := arm t hold a b f g e r s
  obtain ⟨l,n⟩ := arm t hold c d i j e.symm t' v
  by_cases both : q u.a = q u.b ∧ q u.c = q u.d
  · simp [charge,loss,both]
  have o : s(u.x, u.y) ∈ E := by
    by_cases w : q u.a = q u.b
    · rw [Sym2.eq_swap]
      exact n (fun z => both ⟨w,z⟩)
    exact m w
  have y : index E u.x u.y = 1 := ite_eq_left o
  simp only [charge,loss,ite_eq_right both,Tile.load,y]
  omega

theorem forced_tip (t : State graph N q) {i j k : V} (e : graph.Adj i k)
    (f : graph.Adj j k) (p : q i = q 0) (r : q j = q 0) (n : i ≠ j) : q k ≠ q 0 := by
  intro u
  exact n (t.unique (forced t ⟨e.symm,u.trans p.symm⟩) (forced t ⟨f.symm,u.trans r.symm⟩))

theorem fixed_tile (t : State graph N q) (constant : ∀ i ∈ corners, q i = q 0)
    (u : Tile) (h : u ∈ tiles) :
    ∀ z ∈ u.wires, N.Adj z.1 z.2 ↔ start.Adj z.1 z.2 := by
  obtain ⟨a,b,c,d,e,l,m,r,s,t',v⟩ := real u h
  obtain ⟨A,B,C,D,_⟩ := seed_tile u h
  have x := forced_tip t a b (constant _ A) (constant _ B) l
  have y := forced_tip t c d (constant _ C) (constant _ D) m
  have p : ∀ i j k : F2, i ≠ k → j ≠ k → i = j := by decide
  have mid := forced t (show (req graph q).Adj u.x u.y from ⟨e,p _ _ _ x y⟩)
  obtain ⟨xy,ax,bx,cy,dy⟩ := middle u h
  have left {i : V} (b : i ≠ u.y) : ¬N.Adj i u.x := fun w => b (t.unique w.symm mid)
  have right {i : V} (b : i ≠ u.x) : ¬N.Adj i u.y := fun w => b (t.unique w.symm mid.symm)
  simp [Tile.wires,mid,xy,ax,bx,cy,dy,left r,left s,right t',right v]

theorem fixed (t : State graph N q) (step : Fits (Width 5) (Change start N)) : N = start := by
  obtain ⟨E,k,h⟩ := step
  have c := (classify q).2.2 ((losses t h).trans_lt (Nat.lt_succ_iff.mpr k))
  ext i j
  by_cases a : graph.Adj i j
  · obtain ⟨w,r,e⟩ := List.mem_map.mp (listed _ _ a)
    obtain ⟨u,b,l⟩ := List.mem_flatMap.mp r
    have eq : edge w ∈ N.edgeSet ↔ edge w ∈ start.edgeSet := fixed_tile t c u b w l
    rw [e] at eq
    exact eq
  exact iff_of_false (fun z => a (t.sub z)) (fun z => a z.1)

end
end FourColor.Augment.Local.Dod
