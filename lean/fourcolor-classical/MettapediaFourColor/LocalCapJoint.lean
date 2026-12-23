import MettapediaFourColor.LocalCapCircuit

/-!
# A common partner for a family of edge requests

Fix F and xy throughout. Test each pair of requests against a whole
partner, which may depend on the pair. One partner then works for all
requests, even for overlapping subgraphs. On each complementary cycle
a conflict either involves one request and the mark, or two requests.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H P : SimpleGraph V} {x y : V}

/-- Include repeated edges in the test, so single requests count too. -/
def PairTest (G F P : SimpleGraph V) (x y : V) :=
  ∀ a b i j, P.Adj a b → P.Adj i j →
    ∃ K, Partner G F K x y ∧ (G \ K).Adj a b ∧ (G \ K).Adj i j

variable [Fintype V] [DecidableRel G.Adj]

theorem Partner.joint_iff (p : Partner G F H x y) (g : Geometry G) :
    (∃ K, Partner G F K x y ∧ P ≤ G \ K) ↔ PairTest G F P x y := by
  constructor
  · rintro ⟨K,q,keep⟩ a b i j u v
    exact ⟨K,q,keep u,keep v⟩
  intro test
  have sub : P ≤ G := by
    intro i j e
    obtain ⟨_,_,u,_⟩ := test i j i j e e
    exact u.1
  apply p.avoid_of_compatible g sub
  refine ⟨?_,?_,?_⟩
  · rintro ⟨a,b,e,h,t⟩
    obtain ⟨K,q,u,_⟩ := test a b a b e e
    exact (p.compatible_of_avoid g q (le_refl (G \ K))).1 ⟨a,b,u,h,t⟩
  · rintro ⟨a,b,e,h,t⟩
    obtain ⟨K,q,u,_⟩ := test a b a b e e
    exact (p.compatible_of_avoid g q (le_refl (G \ K))).2.1 ⟨a,b,u,h,t⟩
  rintro i j v ⟨a,b,e,h,t⟩ off
  obtain ⟨K,q,u,w⟩ := test a b i j e v
  exact (p.compatible_of_avoid g q (le_refl (G \ K))).2.2 i j w ⟨a,b,u,h,t⟩ off

/-- The subgraphs can be indexed by any type. Even when the family is
empty, the initial partner witnesses feasibility. -/
theorem Partner.family_iff {ι : Type*} (p : Partner G F H x y) (g : Geometry G)
    (parts : ι → SimpleGraph V) :
    (∃ K, Partner G F K x y ∧ ∀ i, parts i ≤ G \ K) ↔
      ∀ i j, ∃ K, Partner G F K x y ∧ parts i ≤ G \ K ∧ parts j ≤ G \ K := by
  constructor
  · rintro ⟨K,q,keep⟩ i j
    exact ⟨K,q,keep i,keep j⟩
  intro test
  have all : PairTest G F (⨆ i, parts i) x y := by
    intro a b c d e f
    obtain ⟨i,u⟩ := iSup_adj.mp e
    obtain ⟨j,v⟩ := iSup_adj.mp f
    obtain ⟨K,q,l,r⟩ := test i j
    exact ⟨K,q,l u,r v⟩
  obtain ⟨K,q,w⟩ := (p.joint_iff g).mpr all
  exact ⟨K,q,fun i => (le_iSup parts i).trans w⟩

/-- Two vertex-disjoint edges, each avoidable by some partner, that no
one partner can spare. -/
def PhaseClash (G F : SimpleGraph V) (x y a b d e : V) :=
  a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧
  (∃ K, Partner G F K x y ∧ (G \ K).Adj a b) ∧
  (∃ K, Partner G F K x y ∧ (G \ K).Adj d e) ∧
  ¬∃ K, Partner G F K x y ∧ (G \ K).Adj a b ∧ (G \ K).Adj d e

/-- On any unmarked cycle take the first and fourth of four consecutive
edges. They are disjoint, but ask for opposite alternating choices. -/
theorem Partner.clash_at {c : V} (p : Partner G F H x y) (g : Geometry G)
    (free : ¬either G F x y c) :
    ∃ a b d e, (G \ F).Adj a b ∧ (G \ F).Adj b c ∧
      (G \ F).Adj c d ∧ (G \ F).Adj d e ∧ PhaseClash G F x y a b d e := by
  obtain ⟨m,mc⟩ := p.first.hit c
  obtain ⟨b,d,l,r,u,v,bd⟩ := arms g (p.first.sub mc)
  have bc : (G \ F).Adj b c := ⟨l.symm,fun h => u (p.first.unique mc h.symm)⟩
  have cd : (G \ F).Adj c d := ⟨r,fun h => v (p.first.unique mc h)⟩
  have extend (i) (t : (G \ F).Adj c i) : ∃ j, (G \ F).Adj i j ∧ c ≠ j := by
    obtain ⟨k,h⟩ := p.first.hit i
    obtain ⟨j,hc,hk,w⟩ := last_neighbor g t.1.symm (p.first.sub h)
      (fun z => t.2 (z.symm ▸ h).symm)
    exact ⟨j,⟨(w j).mpr (.inr (.inl rfl)),fun e => hk (p.first.unique e h)⟩,hc.symm⟩
  obtain ⟨a,ba,ca⟩ := extend b bc.symm
  obtain ⟨e,de,ce⟩ := extend d cd
  have ad : a ≠ d := by rintro rfl; exact g.triangle ba.1 r.symm l
  have be : b ≠ e := by rintro rfl; exact g.triangle l de.1.symm r.symm
  have ae : a ≠ e := by rintro rfl; exact bd (g.square ba.1.symm l.symm r de.1 ca.symm)
  have far (i) (t : (G \ F).Reachable i c) : ¬either G F x y i :=
    fun h => free (h.imp (·.trans t) (·.trans t))
  have away (i) (t : (G \ F).Reachable i c) : Cap.Away x y i := by
    constructor
    · rintro rfl
      exact free (.inl t)
    rintro rfl
    exact free (.inr t)
  have fa := far _ (ba.symm.reachable.trans bc.reachable)
  have fd := far _ cd.symm.reachable
  refine ⟨a,b,d,e,ba.symm,bc,cd,de,ad,ae,bd,be,
    p.spare g ba.symm (fun t => fa (.inl t)) (fun t => fa (.inr t)),
    p.spare g de (fun t => fd (.inl t)) (fun t => fd (.inr t)),?_⟩
  rintro ⟨K,q,h,k⟩
  have yes := (Cap.alternate g q ba.symm bc (away _ bc.reachable) ca.symm).mpr h.2
  have no : ¬K.Adj c d := fun z => bd (q.second.unique yes.symm z)
  exact k.2 ((Cap.alternate g q cd de (away _ cd.symm.reachable) ce).mpr no)

/-- When the marked ends are separate, the singleton test fails exactly
when there is a third component. -/
theorem Partner.no_clash_iff (p : Partner G F H x y) (g : Geometry G)
    (apart : ¬(G \ F).Reachable x y) :
    (¬∃ a b d e, PhaseClash G F x y a b d e) ↔ TwoCycles G F x y := by
  constructor
  · intro no
    refine ⟨apart,fun c => ?_⟩
    by_contra free
    obtain ⟨a,b,d,e,_,_,_,_,h⟩ := p.clash_at g free
    exact no ⟨a,b,d,e,h⟩
  rintro t ⟨a,b,d,e,_,_,_,_,⟨K,q,h⟩,⟨L,w,k⟩,no⟩
  have eq := t.rigid g q w
  subst L
  exact no ⟨K,q,h,k⟩

namespace Cap

/-- The same free cycle that makes the pentagon operation possible
also witnesses the failure of independent single-edge tests. -/
theorem Opening.clash (s : Opening G F x y) (g : Geometry G)
    (p : Partner G F H x y) : ∃ a b d e, PhaseClash G F x y a b d e := by
  obtain ⟨i,j,c,⟨_,l⟩,_,free⟩ := s
  have far : ¬either G F x y c := by
    intro w
    apply free
    rcases l with ⟨u,v⟩|⟨u,v⟩
    · exact w.imp (u.symm.trans ·) (v.symm.trans ·)
    exact (w.imp (u.symm.trans ·) (v.symm.trans ·)).symm
  obtain ⟨a,b,d,e,_,_,_,_,h⟩ := p.clash_at g far
  exact ⟨a,b,d,e,h⟩

/-- The circuit test can use different partners for different pairs.
Its conclusion supplies a single partner missing the intersection. -/
theorem isolate_pairs_iff (g : Geometry G) (p : Partner G F H x y) :
    (∃ K, Partner G F K x y ∧ ¬Touch G F K x y) ↔
    ∃ (W : V → Prop) (P : SimpleGraph V), W y ∧
      (∀ i, W i → ¬(G \ F).Reachable x i) ∧ Encloses P W ∧ PairTest G F P x y := by
  rw [isolate_iff g p]
  constructor
  · rintro ⟨W,P,s,a,h,sub,ok⟩
    exact ⟨W,P,s,a,h,(p.joint_iff g).mp (p.avoid_of_compatible g sub ok)⟩
  rintro ⟨W,P,s,a,h,test⟩
  obtain ⟨K,q,keep⟩ := (p.joint_iff g).mpr test
  exact ⟨W,P,s,a,h,fun _ _ e => (keep e).1,p.compatible_of_avoid g q keep⟩

theorem Five.gain_of_pairs {W : V → Prop} {q : V → F2} {U : Finset V}
    (five : Five G x y) (g : Geometry G) (p : Partner G F H x y)
    (state : Narrow G q U) (start : W y) (away : ∀ i, W i → ¬(G \ F).Reachable x i)
    (ring : Encloses P W) (test : PairTest G F P x y) : ∃ t, Better G q t := by
  obtain ⟨_,k,h⟩ := (isolate_pairs_iff g p).mpr ⟨W,P,start,away,ring,test⟩
  exact gain_of_tait g state ((five.both_finish g k (fun w => h w.1)).1.colour g)

end Cap
end
end FourColor.Augment.Local
