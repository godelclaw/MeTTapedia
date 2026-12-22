import MettapediaFourColor.LocalPivotMove

/-!
# Changing a partner along whole complementary cycles

Fix a perfect matching F. Its partner H meets it just at xy. Away from the
components of G ∖ F containing x and y, we can exchange the two alternating
choices independently. A proposed detour must request the same choice at
all visits to one component. The criterion below works for a whole edge
set, including detours that leave and re-enter a component many times.
-/
namespace FourColor.Augment.Local.Partner
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K P : SimpleGraph V} {x y i j : V}

/-- A detour using an H-edge requires the other phase on its whole component. -/
def request (G F H P : SimpleGraph V) (i : V) :=
  ∃ a b, P.Adj a b ∧ H.Adj a b ∧ (G \ F).Reachable a i

/-- Neither marked end can change phase. Every other requested component
must use only the old partner's edges off F along the detour. -/
def compatible (G F H P : SimpleGraph V) (x y : V) :=
  ¬request G F H P x ∧ ¬request G F H P y ∧
  ∀ i j, P.Adj i j → request G F H P i → ¬ F.Adj i j → H.Adj i j

theorem request.pass (r : request G F H P i) (e : (G \ F).Adj i j) :
    request G F H P j := by
  obtain ⟨a,b,t,h,s⟩ := r
  exact ⟨a,b,t,h,s.trans e.reachable⟩

private def swapOn (G F H : SimpleGraph V) (S : V → Prop) : SimpleGraph V where
  Adj i j := (S i ∧ S j ∧ G.Adj i j ∧ ¬F.Adj i j ∧ ¬H.Adj i j) ∨
    (¬S i ∧ ¬S j ∧ H.Adj i j)
  symm := by
    constructor
    rintro i j (⟨a,b,c,d,e⟩|⟨a,b,c⟩)
    · exact .inl ⟨b,a,c.symm,fun h => d h.symm,fun h => e h.symm⟩
    exact .inr ⟨b,a,c.symm⟩
  loopless := ⟨fun _ h => h.elim (fun t => t.2.2.1.ne rfl) (fun t => t.2.2.ne rfl)⟩

variable [Fintype V] [DecidableRel G.Adj]

private theorem remaining (p : Partner G F H x y) (g : Geometry G)
    (a : i ≠ x) (b : i ≠ y) :
    ∃! j, G.Adj i j ∧ ¬F.Adj i j ∧ ¬H.Adj i j := by
  obtain ⟨u,d⟩ := p.first.hit i
  obtain ⟨v,e⟩ := p.second.hit i
  have n : u ≠ v := by
    rintro rfl
    exact (Sym2.eq_iff.mp ((p.shared _ _).mp ⟨d,e⟩)).elim (fun h => a h.1) (fun h => b h.1)
  obtain ⟨z,l,r,t⟩ := last_neighbor g (p.first.sub d) (p.second.sub e) n
  refine ⟨z,⟨(t z).mpr (.inr (.inl rfl)),fun h => l (p.first.unique h d),
    fun h => r (p.second.unique h e)⟩,?_⟩
  rintro j ⟨m,s,h⟩
  exact ((t j).mp m).resolve_left (fun q => s (q.symm ▸ d)) |>.resolve_right
    (fun q => h (q.symm ▸ e))

private theorem swap_partner (p : Partner G F H x y) (g : Geometry G) {S : V → Prop}
    (l : ¬S x) (r : ¬S y) (cl : ∀ i j, S i → (G \ F).Adj i j → S j) :
    Partner G F (swapOn G F H S) x y := by
  have away (i : V) (s : S i) : i ≠ x ∧ i ≠ y :=
    ⟨fun h => l (h ▸ s),fun h => r (h ▸ s)⟩
  refine ⟨p.first,⟨⟨?_,?_⟩,?_⟩,p.edge,?_⟩
  · intro i j e
    exact e.elim (fun h => h.2.2.1) (fun h => p.second.sub h.2.2)
  · rintro i j k (⟨a,_,m⟩|⟨a,_,m⟩) (⟨b,_,n⟩|⟨b,_,n⟩)
    · exact (p.remaining g (away i a).1 (away i a).2).unique m n
    · exact (b a).elim
    · exact (a b).elim
    exact p.second.unique m n
  · intro i
    by_cases h : S i
    · obtain ⟨j,d,_⟩ := p.remaining g (away i h).1 (away i h).2
      exact ⟨j,.inl ⟨h,cl i j h ⟨d.1,d.2.1⟩,d⟩⟩
    obtain ⟨j,d⟩ := p.second.hit i
    refine ⟨j,.inr ⟨h,fun s => h (cl j i s ⟨(p.second.sub d).symm,?_⟩),d⟩⟩
    intro m
    exact (Sym2.eq_iff.mp ((p.shared _ _).mp ⟨m,d.symm⟩)).elim
      (fun z => (away j s).1 z.1) (fun z => (away j s).2 z.1)
  intro i j
  constructor
  · rintro ⟨f,⟨_,_,_,n,_⟩|⟨_,_,h⟩⟩
    · exact (n f).elim
    exact (p.shared i j).mp ⟨f,h⟩
  intro t
  have h := (p.shared i j).mpr t
  rcases Sym2.eq_iff.mp t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨h.1,.inr ⟨l,r,h.2⟩⟩
  exact ⟨h.1,.inr ⟨r,l,h.2⟩⟩

theorem avoid_of_compatible (p : Partner G F H x y) (g : Geometry G) (sub : P ≤ G)
    (ok : compatible G F H P x y) :
    ∃ K, Partner G F K x y ∧ P ≤ G \ K := by
  refine ⟨_,p.swap_partner g ok.1 ok.2.1 (fun _ _ h e => h.pass e),?_⟩
  intro i j e
  refine ⟨sub e,?_⟩
  rintro (⟨s,_,_,n,h⟩|⟨s,_,h⟩)
  · exact h (ok.2.2 i j e s n)
  exact s ⟨i,j,e,h,.refl _⟩

private def changed (H K : SimpleGraph V) (i : V) :=
  ∀ j, H.Adj i j → ¬K.Adj i j

private theorem next (p : Partner G F H x y) (q : Partner G F K x y)
    (g : Geometry G) (d : changed H K i) (e : (G \ F).Adj i j) :
    (H.Adj i j ∨ K.Adj i j) ∧ changed H K j := by
  obtain ⟨u,f⟩ := p.first.hit i
  obtain ⟨v,h⟩ := p.second.hit i
  obtain ⟨w,k⟩ := q.second.hit i
  have a : u ≠ v := by
    rintro rfl
    exact d u h ((q.shared i u).mpr ((p.shared i u).mp ⟨f,h⟩)).2
  have b : u ≠ w := by
    rintro rfl
    exact d u ((p.shared i u).mpr ((q.shared i u).mp ⟨f,k⟩)).2 k
  have c : v ≠ w := by rintro rfl; exact d v h k
  have r := list_three g (p.first.sub f) (p.second.sub h) (q.second.sub k) a b c j e.1
  rcases r with rfl|rfl|rfl
  · exact (e.2 f).elim
  · refine ⟨.inl h,?_⟩
    intro t ht kt
    have eq := p.second.unique ht h.symm
    subst t
    exact d _ h kt.symm
  refine ⟨.inr k,?_⟩
  intro t ht kt
  have eq := q.second.unique kt k.symm
  subst t
  exact d _ ht.symm k

theorem compatible_of_avoid (p : Partner G F H x y) (g : Geometry G)
    (q : Partner G F K x y) (avoid : P ≤ G \ K) :
    compatible G F H P x y := by
  have force (v : V) (h : request G F H P v) : changed H K v := by
    obtain ⟨a,b,t,z,⟨w⟩⟩ := h
    have start : changed H K a := by
      intro c u r
      have eq := p.second.unique u z
      subst c
      exact (avoid t).2 r
    clear t z
    induction w with
    | nil => exact start
    | cons e _ ih => exact ih (p.next q g start e).2
  refine ⟨fun h => force x h y p.mark.2 q.mark.2,
    fun h => force y h x p.mark.2.symm q.mark.2.symm,?_⟩
  intro i j e r f
  exact (p.next q g (force _ r) ⟨(avoid e).1,f⟩).1.resolve_right (avoid e).2

/-- All edge requests must be met by the same partner. -/
theorem avoid_iff (p : Partner G F H x y) (g : Geometry G) (sub : P ≤ G) :
    (∃ K, Partner G F K x y ∧ P ≤ G \ K) ↔ compatible G F H P x y :=
  ⟨fun ⟨_,q,e⟩ => p.compatible_of_avoid g q e,p.avoid_of_compatible g sub⟩

theorem finish (p : Partner G F H x y) (g : Geometry G) (sub : P ≤ G)
    (ok : compatible G F H P x y) (detour : P.Reachable x y) :
    TaitColorable G := by
  obtain ⟨K,q,h⟩ := p.avoid_of_compatible g sub ok
  exact Classical.byContradiction fun no => q.symm.split g no (detour.mono h)

/-- A single off-matching edge on a component away from the mark can
always be spared. The exchange may run around an arbitrarily long cycle. -/
theorem spare (p : Partner G F H x y) (g : Geometry G)
    (e : (G \ F).Adj i j)
    (l : ¬(G \ F).Reachable x i) (r : ¬(G \ F).Reachable y i) :
    ∃ K, Partner G F K x y ∧ (G \ K).Adj i j := by
  by_cases h : H.Adj i j
  · have cl (a b) (t : (G \ F).Reachable i a) (u : (G \ F).Adj a b) :=
      t.trans u.reachable
    refine ⟨_,p.swap_partner g (fun z => l z.symm) (fun z => r z.symm) cl,e.1,?_⟩
    rintro (⟨_,_,_,_,n⟩|⟨n,_⟩)
    · exact n h
    exact n (.refl _)
  exact ⟨_,p,e.1,h⟩

/-- The opposite choice on a free component is available as well. -/
theorem take_edge (p : Partner G F H x y) (g : Geometry G)
    (e : (G \ F).Adj i j)
    (l : ¬(G \ F).Reachable x i) (r : ¬(G \ F).Reachable y i) :
    ∃ K, Partner G F K x y ∧ K.Adj i j := by
  by_cases h : H.Adj i j
  · exact ⟨_,p,h⟩
  have cl (a b) (t : (G \ F).Reachable i a) (u : (G \ F).Adj a b) :=
    t.trans u.reachable
  exact ⟨_,p.swap_partner g (fun z => l z.symm) (fun z => r z.symm) cl,
    .inl ⟨.refl _,e.reachable,e.1,e.2,h⟩⟩

/-- A path joining the marked ends in the current complement is a finish.
Each change keeps the mark and one whole matching. -/
inductive Escape (G : SimpleGraph V) (x y : V) : SimpleGraph V → ℕ → Prop
  | here {M n} : (G \ M).Reachable x y → Escape G x y M n
  | step {M N n} : Partner G M N x y → Escape G x y N n → Escape G x y M (n+1)

variable {n : ℕ}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Escape.rev (s : Escape G x y F n) : Escape G y x F n := by
  induction s with
  | here e => exact .here e.symm
  | step p _ ih => exact .step p.rev ih

omit [Fintype V] [DecidableRel G.Adj] in
theorem Escape.weaken (s : Escape G x y F n) : Escape G x y F (n+1) := by
  induction s with
  | here e => exact .here e
  | step p _ ih => exact .step p ih

/-- Only the last complement is used to finish. Earlier choices are
retained as witnesses to the permitted exchanges. -/
theorem Escape.colour (s : Escape G x y F n) (p : Partner G F H x y) (g : Geometry G) :
    TaitColorable G := by
  induction s generalizing H with
  | here e => exact Classical.byContradiction fun nt => p.split g nt e
  | step q _ ih => exact ih q.symm

end
end FourColor.Augment.Local.Partner
