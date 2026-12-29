import MettapediaFourColor.LocalPortStrideEscape
import MettapediaFourColor.LocalPortSeamRows

/-!
# Reading arbitrarily long even rows from the rotation

On the rim of the hub, use positions 1 through 2n for the petals.
Each pair of consecutive neighbours determines the vertex on their
other face. The odd indices give the sides and the even indices give
the posts. No distinctness assumption on the second row is used.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

section

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W}

/-- The right post of one column becomes the left post of the next. -/
def columns (f z : ℕ → W) (u : ℕ) : ℕ → List (Tile W)
  | 0 => []
  | n+1 => ⟨f (u+1),f (u+2),z (u+2),z (u+1)⟩ :: columns f z (u+2) n

variable {f z : ℕ → W} {n u : ℕ}

theorem first (f z : ℕ → W) (u n : ℕ) :
    front (f (u + 2 * n + 1)) (columns f z u n) = f (u+1) := by
  cases n
  · simp [front,columns]
  rfl

theorem mem_sites (f z : ℕ → W) (u n : ℕ) (x : W) :
    x ∈ sites (columns f z u n) ↔ ∃ k, u < k ∧ k ≤ u + 2 * n ∧ f k = x := by
  induction n generalizing u with
  | zero =>
    simp only [columns, sites, mul_zero, add_zero, List.not_mem_nil, false_iff, not_exists]
    intros; omega
  | succ n ih =>
    rw [columns,sites,List.mem_cons,List.mem_cons,ih]
    constructor
    · rintro (rfl|rfl|⟨k,y,t,rfl⟩)
      · exact ⟨u+1,by omega,by omega,rfl⟩
      · exact ⟨u+2,by omega,by omega,rfl⟩
      exact ⟨k,by omega,by omega,rfl⟩
    rintro ⟨k,y,t,rfl⟩
    rcases (show k = u+1 ∨ k = u+2 ∨ u+2 < k by omega) with e|e|e
    · exact .inl (congrArg _ e)
    · exact .inr (.inl (congrArg _ e))
    exact .inr (.inr ⟨k,e,by omega,rfl⟩)

theorem simple (inj : ∀ i j, i ≤ u + 2 * n → j ≤ u + 2 * n → f i = f j → i = j) :
    (sites (columns f z u n)).Nodup := by
  induction n generalizing u with
  | zero => simp [sites,columns]
  | succ n ih =>
    simp only [columns,sites,List.nodup_cons,List.mem_cons,not_or,mem_sites]
    refine ⟨⟨fun e => ?_,?_⟩,?_,ih (fun i j a b => inj i j (by omega) (by omega))⟩
    · have := inj _ _ (by omega) (by omega) e
      omega
    · rintro ⟨k,a,b,e⟩
      have := inj _ _ (by omega) (by omega) e
      omega
    rintro ⟨k,a,b,e⟩
    have := inj _ _ (by omega) (by omega) e
    omega

def Petals (R : Data G) (h : W) (f z : ℕ → W) (u n : ℕ) :=
  ∀ i, u ≤ i → i < u + 2 * n →
    RimAt R (f (i+1)) ![h, f i, z i, z (i+1), f (i+2)]

theorem Petals.next (b : Petals R h f z u (n + 1)) : Petals R h f z (u+2) n :=
  fun i a c => b i (by omega) (by omega)

theorem Petals.rows (b : Petals R h f z u n) :
    Row G h (f u) (z u) (columns f z u n) (f (u + 2 * n + 1)) := by
  induction n generalizing u with
  | zero => exact .stop
  | succ n ih =>
    have left := b u le_rfl (by omega)
    have right := b (u+1) (by omega) (by omega)
    rw [columns,show u+2*(n+1)+1 = u + 2 + 2 * n + 1 by omega]
    refine .next ?_ ?_ (ih b.next)
    · intro j e
      obtain ⟨i,rfl⟩ := left.covers e
      fin_cases i
      exacts [.inr (.inr (.inl rfl)),.inl rfl,.inr (.inl rfl),.inr (.inr (.inr (.inl rfl))),
        .inr (.inr (.inr (.inr rfl)))]
    intro j e
    rw [first]
    obtain ⟨i,rfl⟩ := right.covers e
    fin_cases i
    exacts [.inr (.inr (.inl rfl)),.inl rfl,.inr (.inr (.inr (.inl rfl))),.inr (.inl rfl),
      .inr (.inr (.inr (.inr rfl)))]

theorem Petals.even (b : Petals R h f z u n) :
    ∀ t ∈ columns f z u n, G.Adj h t.v ∧ G.Adj t.v t.h := by
  induction n generalizing u with
  | zero => simp [columns]
  | succ n ih =>
    have right := b (u+1) (by omega) (by omega)
    intro t mt
    rcases List.mem_cons.mp mt with rfl|e
    · exact ⟨(right.spoke 0).symm,right.spoke 3⟩
    exact ih b.next _ e

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem Petals.edges (b : Petals R h f z u n) :
    G.Adj (f u) (f (u+1)) → G.Adj (z u) (f (u+1)) →
    Edges G (f u) (z u) (columns f z u n) (f (u + 2 * n + 1)) := by
  induction n generalizing u with
  | zero =>
    simp only [mul_zero,add_zero,columns]
    exact .stop
  | succ n ih =>
    intro _ _
    have left := b u le_rfl (by omega)
    have right := b (u+1) (by omega) (by omega)
    rw [columns,show u+2*(n+1)+1 = u + 2 + 2 * n + 1 by omega]
    exact .next (left.spoke 1).symm (left.spoke 2).symm (left.spoke 3).symm
      (right.spoke 1).symm (right.spoke 2).symm (right.spoke 3).symm
      (ih b.next (right.spoke 4) (right.edge geo.triangular 3))

end

/-!
## A degree condition supplies the full layout of a fan
-/
section

variable {W : Type} {G : SimpleGraph W} {R : Data G} {h : W}
  {f z : ℕ → W} {n u : ℕ}

/-- The hub and its list of petals, with the three terminal vertices
outside the hole. -/
structure Outline (G : SimpleGraph W) (h : W) (f : ℕ → W) (n : ℕ) : Prop where
  adj : ∀ i, G.Adj h (f i)
  cover : ∀ y, G.Adj h y → ∃ i, i ≤ 2 * n + 2 ∧ f i = y
  inj : ∀ i j, i ≤ 2 * n + 2 → j ≤ 2 * n + 2 → f i = f j → i = j

local notation "I" => (Hole h (columns f z 0 n))

theorem Outline.out (o : Outline G h f n) (i : ℕ)
    (hi : i = 0 ∨ i = 2 * n + 1 ∨ i = 2 * n + 2) : ¬ I (f i) := by
  rintro (e|m)
  · exact (o.adj i).symm.ne e
  obtain ⟨k,lo,up,eq⟩ := (mem_sites _ _ _ _ _).mp m
  have := o.inj _ _ (by omega) (by omega) eq
  omega

theorem Outline.away (o : Outline G h f n) {x : W} (ne : x ≠ h) (off : ¬ G.Adj h x) :
    ¬ I x := by
  rintro (e|m)
  · exact ne e
  obtain ⟨i,_,_,rfl⟩ := (mem_sites _ _ _ _ _).mp m
  exact off (o.adj i)

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo

theorem Petals.away {j} (o : Outline G h f n) {k} (b : Petals R h f z u k)
    (pos : 0 < k) (lo : u ≤ j) (hi : j ≤ u + 2 * k) : ¬ I (z j) := by
  by_cases e : j = u
  · subst j
    have r := b u le_rfl (by omega)
    exact o.away (fun h => (show (2 : Fin 5) ≠ 0 by decide) (r.dist h))
      (r.no_chord geo 0 2 (by decide) (by decide))
  have r := b (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at r
  exact o.away (fun h => (show (3 : Fin 5) ≠ 0 by decide) (r.dist h))
    (r.no_chord geo 0 3 (by decide) (by decide))

theorem Petals.far (o : Outline G h f n) {k} (b : Petals R h f z u k) :
    ∀ t ∈ columns f z u k, ¬ I t.x ∧ ¬ I t.h := by
  induction k generalizing u with
  | zero => simp [columns]
  | succ k ih =>
    intro t mt
    rcases List.mem_cons.mp mt with rfl|e
    · exact ⟨b.away geo o (j := u+1) (by omega) (by omega) (by omega),
        b.away geo o (j := u+2) (by omega) (by omega) (by omega)⟩
    exact ih b.next _ e

theorem layout (o : Outline G h f n) (b : Petals R h f z 0 n) (pos : 0 < n) :
    Layout G h (f 0) (z 0) (columns f z 0 n) (f (2 * n + 1)) (f (2 * n + 2)) := by
  refine ⟨by simpa only [zero_add] using b.rows,?_,?_,
    simple fun i j l r => o.inj _ _ (by omega) (by omega),
    o.out _ (.inl rfl), b.away geo o pos le_rfl (by omega),
    o.out _ (.inr (.inl rfl)), o.out _ (.inr (.inr rfl)), b.far geo o⟩
  · intro j e
    obtain ⟨i,hi,rfl⟩ := o.cover _ e
    rcases (show (0 < i ∧ i ≤ 2 * n) ∨ i = 0 ∨ i = 2 * n + 1 ∨ i = 2 * n + 2 by omega) with
      ⟨lo,up⟩|rfl|rfl|rfl
    · exact .inl ((mem_sites _ _ _ _ _).mpr ⟨i,lo,by omega,rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr rfl))
  intro e
  obtain ⟨i,_,_,eq⟩ := (mem_sites _ _ _ _ _).mp e
  exact (o.adj i).symm.ne eq

abbrev index {k : ℕ} [NeZero k] (r : Fin k → W) (i : ℕ) := r i

omit geo [G.LocallyFinite] in
theorem outline {r : Fin (2 * n + 3) → W} (b : RimAt R h r) : Outline G h (index r) n := by
  refine ⟨fun i => b.spoke _,?_,?_⟩
  · intro y adj
    obtain ⟨i,rfl⟩ := b.covers adj
    exact ⟨i.val,by omega,by simp [index]⟩
  intro i j a b' eq
  have t := congrArg Fin.val (b.dist eq)
  rwa [Fin.val_natCast,Nat.mod_eq_of_lt (by omega),Fin.val_natCast,Nat.mod_eq_of_lt (by omega)] at t

open Pentads.Curvature.Seam

theorem petals [Finite W] {r Z : Fin (2 * n + 3) → W} (b : RimAt R h r) (op : Opposite R r Z)
    (five : ∀ i, 0 < i → i ≤ 2 * n → G.degree (index r i) = 5) :
    Petals R h (index r) (index Z) 0 n := by
  intro i _ hi
  have col := Pentads.Curvature.Seam.surround geo b op (i := (↑(i+1)))
    (five (i+1) (by omega) (by omega))
  simp only [Nat.cast_add_one,add_sub_cancel_right] at col
  simpa only [index,Nat.cast_add_one,show i+2 = i+1+1 from rfl] using col

end

/-!
## Comparing one successful exchange with all histories on a fixed axis
-/
section

variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {l a r m h : W} {s : List (Tile W)} {t : Tile W}
  {p q : W → Ink} {n : ℕ} {f z : ℕ → W}

/-- The outside word is L A (X A)ⁿ L M with L, A, X, M all distinct. -/
structure Stripe (p : W → Ink) (l a : W) (t : Tile W) (s : List (Tile W))
    (r m : W) : Prop where
  lr : p l = p r
  la : p l ≠ p a
  lx : p l ≠ p t.x
  lm : p l ≠ p m
  ax : p a ≠ p t.x
  am : p a ≠ p m
  mx : p m ≠ p t.x
  posts : ∀ i ∈ t::s, p i.h = p a
  sides : ∀ i ∈ s, p i.x = p t.x

local notation "I" => (Hole h (t::s))
local notation "J" => (erase G I)

def Escapes (G : SimpleGraph W) (h : W) (s : List (Tile W)) (p : W → Ink)
    (d : Ink) (y : W) :=
  ∃ q, Agrees (Hole h s) (Vertex.flip (erase G (Hole h s)) p d y) q ∧ Vertex.Proper G q

/-- All statements concern the same start and the same deleted sites.
The choice of root is determined by one bit of connectivity. -/
structure Choice (G : SimpleGraph W) (h l a : W) (t : Tile W) (s : List (Tile W))
    (p : W → Ink) : Prop where
  apart : p l + p t.x ≠ 0
  linked : (Vertex.chains (erase G (Hole h (t::s))) p (p l + p t.x)).Reachable l t.x →
    Escapes G h (t::s) p (p l + p t.x) a
  free : ¬ (Vertex.chains (erase G (Hole h (t::s))) p (p l + p t.x)).Reachable l t.x →
    Escapes G h (t::s) p (p l + p t.x) l
  blocked : ∀ v q, Axis (erase G (Hole h (t::s))) (p l + p a) p v →
    Agrees (Hole h (t::s)) v q → ¬Vertex.Proper G q

theorem decide_move (layout : Layout G h l a (t::s) r m)
    (disk : Divides (erase G (· = t.u)) ![l, a, t.x, t.v, h])
    (hm : G.Adj h m) (even : ∀ i ∈ t::s, G.Adj h i.v ∧ G.Adj i.v i.h)
    (edges : Edges G l a (t::s) r) (start : G.Adj l a)
    (ok : Vertex.Proper J p) (b : Stripe p l a t s r m) : Choice G h l a t s p := by
  have nz : ∀ u v : Ink, u ≠ v → u + v ≠ 0 := by decide +kernel
  have axis : p l + p t.x = p a + p m := (show ∀ l x a m : Ink,
    l ≠ a → l ≠ x → l ≠ m → a ≠ x → a ≠ m → m ≠ x → l+x = a+m by
    decide +kernel) _ _ _ _ b.la b.lx b.lm b.ax b.am b.mx
  refine ⟨nz _ _ b.lx,?_,?_,?_⟩
  · intro hit
    have stay := shield layout disk hm even b.la b.lx b.lm b.ax b.am b.mx b.posts hit
    obtain ⟨v,q,_,_,agree,proper,fix⟩ := choose_turn layout ok (fun _ => stay)
      b.lr b.la b.lx b.lm b.ax b.am b.mx b.posts b.sides
    obtain ⟨_,e,_⟩ := fix.resolve_left (fun u => u.1 hit)
    exact ⟨q,by rwa [axis,← e],proper⟩
  · intro miss
    obtain ⟨q,agree,e,_⟩ :=
      unlinked layout ok b.la b.ax (by rw [← b.lr]; exact b.la.symm) b.am b.posts miss
    exact ⟨q,agree,e⟩
  intro v q walk agree proper
  have low : bit (p l + p a) (p l) = bit (p l + p a) (p a) :=
    (show ∀ x y : Ink, bit (x+y) x = bit (x+y) y by decide +kernel) _ _
  refine no_fixed_axis layout edges start (nz _ _ b.la) rfl low.symm ?_
    (by rw [← b.lr]) walk agree proper
  intro i mi
  rw [b.posts i mi]
  have x : p i.x = p t.x := by
    rcases List.mem_cons.mp mi with rfl|e
    · rfl
    exact b.sides _ e
  rw [x]
  exact ⟨third _ _ _ _ (nz _ _ b.la) low b.la b.lx b.ax,low.symm⟩

variable [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)
include geo in
theorem recognise (o : Outline G h f n) (b : Petals R h f z 0 n)
    (shape : columns f z 0 n = t::s)
    (disk : ∀ (u) (r : Fin 5 → W), RimAt R u r → Divides (erase G (· = u)) (fun i => r (i + 1)))
    (ok : Vertex.Proper J p)
    (word : Stripe p (f 0) (z 0) t s (f (2 * n + 1)) (f (2 * n + 2))) :
    Choice G h (f 0) (z 0) t s p := by
  have pos : 0 < n := by
    cases n
    · simp [columns] at shape
    omega
  have rim : RimAt R t.u ![h, f 0, z 0, t.x, t.v] := by
    have first := b 0 le_rfl (by omega)
    cases n with
    | zero => omega
    | succ k =>
      rw [columns] at shape
      rw [← (List.cons.inj shape).1]
      exact first
  have lay := layout geo o b pos
  have even := b.even
  have edges := b.edges geo (by
    have c := b 0 le_rfl (by omega)
    exact (c.spoke 1).symm) (by
      have c := b 0 le_rfl (by omega)
      exact (c.spoke 2).symm)
  simp only [zero_add,shape] at lay even edges
  refine decide_move lay ?_ (o.adj (2 * n + 2)) even edges (rim.edge geo.triangular 1) ok word
  have eq : (fun i => (![h, f 0, z 0, t.x, t.v] : Fin 5 → W) (i+1)) =
      ![f 0, z 0, t.x, t.v, h] := by funext i; fin_cases i <;> rfl
  rw [← eq]
  exact disk _ _ rim
end

end
end FourColor.Augment.Local.Port.Dual.Moment.Paired.Stride
