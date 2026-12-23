import MettapediaFourColor.LocalCapIntersection

/-!
# Isolating one end of a mark by a circuit

A circuit through y disjoint from the x-component outside F suffices
if the partner can spare all circuit edges at once. Conversely, every
lost intersection gives exactly such a circuit. The certificate uses
local degree two and one joint phase test. A pentagon can supply the
circuit from a single vertex on a free complementary cycle.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K P : SimpleGraph V} {x y a b c d : V} {W : V → Prop}

/-- At each vertex of W, two distinct P-neighbours are still in W.
Other components of P do not have to be removed from the request. -/
def Encloses (P : SimpleGraph V) (W : V → Prop) :=
  ∀ i, W i → ∃ j k, j ≠ k ∧ P.Adj i j ∧ W j ∧ P.Adj i k ∧ W k

variable [Fintype V] [DecidableRel G.Adj]

theorem Encloses.traps (h : Encloses P W) (g : Geometry G)
    (full : Full G K) (sub : P ≤ G \ K) (start : W y) :
    ∀ z, (G \ K).Reachable y z → W z := by
  intro z w
  rw [reachable_iff_reflTransGen] at w
  induction w with
  | refl => exact start
  | @tail i j _ e ih =>
    obtain ⟨u,v,ne,l,s,r,t⟩ := h i ih
    obtain ⟨k,m⟩ := full.hit i
    have uk : u ≠ k := by rintro rfl; exact (sub l).2 m
    have vk : v ≠ k := by rintro rfl; exact (sub r).2 m
    rcases list_three g (sub l).1 (sub r).1 (full.sub m) ne uk vk j e.1 with rfl|rfl|rfl
    · exact s
    · exact t
    exact (e.2 m).elim

/-- Eliminate an unknown partner. All requests use one phase per free
component, including when a circuit visits that component repeatedly. -/
theorem isolate_iff (g : Geometry G) (p : Partner G F H x y) :
    (∃ K, Partner G F K x y ∧ ¬Touch G F K x y) ↔
    ∃ (W : V → Prop) (P : SimpleGraph V), W y ∧
      (∀ i, W i → ¬(G \ F).Reachable x i) ∧ Encloses P W ∧
      P ≤ G ∧ compatible G F H P x y := by
  constructor
  · rintro ⟨K,q,miss⟩
    let W := (G \ K).Reachable y
    have sub : inside (G \ K) W ≤ G \ K := fun _ _ e => e.1
    refine ⟨W,inside (G \ K) W,.refl _,fun i h t => miss ⟨i,t,h⟩,?_,
      fun _ _ e => (sub e).1,p.compatible_of_avoid g q sub⟩
    intro i hi
    obtain ⟨j,m⟩ := q.second.hit i
    obtain ⟨u,v,a,b,ju,jv,ne⟩ := arms g (q.second.sub m)
    have l : (G \ K).Adj i u := ⟨a,fun e => ju (q.second.unique m e)⟩
    have r : (G \ K).Adj i v := ⟨b,fun e => jv (q.second.unique m e)⟩
    have s := hi.trans l.reachable
    have t := hi.trans r.reachable
    exact ⟨u,v,ne,⟨l,hi,s⟩,s,⟨r,hi,t⟩,t⟩
  rintro ⟨W,P,start,away,ring,sub,ok⟩
  obtain ⟨K,q,keep⟩ := p.avoid_of_compatible g sub ok
  refine ⟨K,q,?_⟩
  rintro ⟨i,u,v⟩
  exact away i (ring.traps g q.second keep start i v) u

theorem Five.circuit_finish (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y) (start : W y)
    (away : ∀ i, W i → ¬(G \ F).Reachable x i) (ring : Encloses P W)
    (sub : P ≤ G) (ok : compatible G F H P x y) : Success G F := by
  obtain ⟨_,q,h⟩ := (isolate_iff g p).mpr ⟨W,P,start,away,ring,sub,ok⟩
  exact (five.both_finish g q (fun k => h k.1)).1

/-- A second pentagon y-a-b-c-d-y avoids the marked edge. Only b has
to be on a cycle outside F containing neither end of the mark. The
matching pattern and the common phase choice are consequences. -/
theorem Five.free_pentagon (five : Five G x y) (g : Geometry G)
    (p : Partner G F H x y) (ya : G.Adj y a) (ab : G.Adj a b)
    (bc : G.Adj b c) (cd : G.Adj c d) (yd : G.Adj y d)
    (ax : a ≠ x) (dx : d ≠ x) (ad : a ≠ d)
    (free : ¬either G F x y b) : Success G F := by
  by_cases joined : (G \ F).Reachable x y
  · exact ⟨x,y,H,p,.here joined⟩
  have ya' := p.rev.off_arm ya ax
  have yd' := p.rev.off_arm yd dx
  have f : F.Adj a b := by
    by_contra n
    exact free (.inr (ya'.reachable.trans (show (G \ F).Adj a b from ⟨ab,n⟩).reachable))
  have ac : a ≠ c := by rintro rfl; exact g.triangle ya cd yd.symm
  have gap : (G \ F).Adj b c := ⟨bc,fun w => ac (p.first.unique f.symm w)⟩
  have far : ¬either G F x y c :=
    fun h => free (h.imp (·.trans gap.symm.reachable) (·.trans gap.symm.reachable))
  have h : F.Adj c d := by
    by_contra n
    exact far (.inr (yd'.reachable.trans (show (G \ F).Adj c d from ⟨cd,n⟩).symm.reachable))
  obtain ⟨K,q,mid⟩ := p.spare g gap (fun w => free (.inl w)) (fun w => free (.inr w))
  have l := q.rev.symm.off_arm ya ax
  have r := q.rev.symm.off_arm yd dx
  have u := q.off_other f ax ya.ne.symm
  have v := q.off_other h.symm dx yd.ne.symm
  have yb : y ≠ b := by rintro rfl; exact free (.inr (.refl _))
  have yc : y ≠ c := by rintro rfl; exact far (.inr (.refl _))
  have bd : b ≠ d := by rintro rfl; exact free (.inr yd'.reachable)
  let W := fun i => i = y ∨ i = a ∨ i = b ∨ i = c ∨ i = d
  have ring : Encloses (G \ K) W := by
    rintro i (rfl|rfl|rfl|rfl|rfl)
    · exact ⟨_,_,ad,l,by simp [W],r,by simp [W]⟩
    · exact ⟨_,_,yb,l.symm,by simp [W],u,by simp [W]⟩
    · exact ⟨_,_,ac,u.symm,by simp [W],mid,by simp [W]⟩
    · exact ⟨_,_,bd,mid.symm,by simp [W],v.symm,by simp [W]⟩
    exact ⟨_,_,yc,r.symm,by simp [W],v,by simp [W]⟩
  apply five.exchange_of_disjoint g q
  intro i e t
  rcases ring.traps g q.second le_rfl (.inl rfl : W y) i t with rfl|rfl|rfl|rfl|rfl
  · exact joined e
  · exact joined (e.trans ya'.symm.reachable)
  · exact free (.inl e)
  · exact far (.inl e)
  exact joined (e.trans yd'.symm.reachable)

/-- Two pentagons at y. One contains xy and the other avoids it.
The vertex b is two edges past y on the second pentagon. -/
def DoubleFive (G : SimpleGraph V) (x y b : V) :=
  Five G x y ∧ ∃ a c d, G.Adj y a ∧ G.Adj a b ∧ G.Adj b c ∧
    G.Adj c d ∧ G.Adj y d ∧ a ≠ x ∧ d ≠ x ∧ a ≠ d

/-- Detect a useful corner directly from the current matching and the
previous mark uv. The new partner need not be supplied. -/
def Opening (G F : SimpleGraph V) (u v : V) :=
  ∃ x y b, Link G F u v x y ∧ DoubleFive G x y b ∧ ¬either G F x y b

variable {u v : V}

theorem Opening.finish (s : Opening G F u v) (g : Geometry G)
    (p : Partner G F H u v) : Success G F := by
  by_cases joined : (G \ F).Reachable u v
  · exact ⟨_,_,_,p,.here joined⟩
  obtain ⟨x,y,b,link,⟨five,a,c,d,ya,ab,bc,cd,yd,ax,dx,ad⟩,free⟩ := s
  obtain ⟨K,q⟩ := (p.sites g joined).mpr link
  exact five.free_pentagon g q ya ab bc cd yd ax dx ad free

/-- In a class resisting improvement the far vertex lies
on one of the two marked cycles. -/
theorem corner_forced {R : V → V → V} {q : V → F2} {U : Finset V}
    (r : Residual G R q U) (g : Geometry G) (p : Partner G F H u v)
    (link : Link G F u v x y) (corner : DoubleFive G x y b) : either G F x y b := by
  by_contra free
  have w : Opening G F u v := ⟨x,y,b,link,corner,free⟩
  obtain ⟨_,_,_,pair,exit⟩ := w.finish g p
  exact r.no_escape pair exit

theorem Opening.gain {q : V → F2} {U : Finset V}
    (s : Opening G F u v) (g : Geometry G) (p : Partner G F H u v)
    (state : Narrow G q U) : ∃ t, Better G q t :=
  gain_of_tait g state ((s.finish g p).colour g)

end
end FourColor.Augment.Local.Cap
