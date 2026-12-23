import MettapediaFourColor.LocalReturnTrace

/-!
# Changing a mark with all spare phases retained

The marked part is recomputed by alternation. All remaining decisions
are read from one old partner. Every possible new partner is obtained
this way, even with an arbitrary number of spare cycles.
-/
namespace FourColor.Augment.Local.Cap
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K J : SimpleGraph V} {x y i j u v : V}

def SameFree (G F H K : SimpleGraph V) (x y : V) :=
  ∀ a b, ¬either G F x y a → (H.Adj a b ↔ K.Adj a b)

theorem same_region [Finite V] (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)
    (q : Partner G F K i j) (v : V) : either G F i j v ↔ either G F x y v := by
  rcases (p.link apart q).2 with ⟨l,r⟩|⟨l,r⟩
  · exact ⟨fun h => h.imp (l.trans ·) (r.trans ·),
      fun h => h.imp (l.symm.trans ·) (r.symm.trans ·)⟩
  exact ⟨fun h => (h.imp (r.trans ·) (l.trans ·)).symm,
    fun h => (h.imp (l.symm.trans ·) (r.symm.trans ·)).symm⟩

/-- Paste the spare cycles of K back onto the old marked component pair.
This accounts for all K without enumerating partners at the new mark. -/
theorem pullback [Finite V] (p : Partner G F H x y) (apart : ¬(G \ F).Reachable x y)
    (q : Partner G F K i j) : ∃ J, Partner G F J x y ∧ SameFree G F J K x y := by
  have a := (same_region p apart q i).mp (.inl (.refl _))
  have b := (same_region p apart q j).mp (.inr (.refl _))
  have r := paste_partner q p a b (.inl (.refl _)) (.inr (.refl _))
    (fun _ _ h e _ => h.imp (·.trans e.reachable) (·.trans e.reachable))
  refine ⟨_,r,fun u v miss => ⟨?_,?_⟩⟩
  · rintro (⟨h,_,_⟩|⟨_,_,e⟩)
    · exact (miss h).elim
    exact e
  intro e
  have off : (G \ F).Adj u v :=
    q.symm.off_other e (fun s => miss (s.symm ▸ a)) (fun s => miss (s.symm ▸ b))
  exact .inr ⟨miss,fun t => miss (t.imp (·.trans off.symm.reachable)
    (·.trans off.symm.reachable)),e⟩

def recut (G F H : SimpleGraph V) (i j : V) :=
  safe G F i j ⊔ inside (G \ H) (fun u => ¬either G F i j u)

variable [Fintype V] [DecidableRel G.Adj]

theorem recut_eq (g : Geometry G) (q : Partner G F K i j)
    (keep : SameFree G F H K i j) : recut G F H i j = G \ K := by
  apply le_antisymm
  · refine sup_le (safe_le g q) ?_
    intro u v e
    exact ⟨e.1.1,fun k => e.1.2 ((keep u v e.2.1).mpr k)⟩
  intro u v e
  by_cases seen : either G F i j u
  · exact .inl (traced g q seen e)
  by_cases f : F.Adj u v
  · exact .inl (.inl ⟨f,fun h => e.2 (((q.shared _ _).mpr h).2)⟩)
  have t := (show (G \ F).Adj u v from ⟨e.1,f⟩).symm.reachable
  exact .inr ⟨⟨e.1,fun h => e.2 ((keep u v seen).mp h)⟩,seen,
    fun a => seen (a.imp (·.trans t) (·.trans t))⟩

/-- One complete decision using the old phases and the new mark. -/
theorem retarget (g : Geometry G) (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (site : Site G F i j) :
    ∃! K, Partner G F K i j ∧ G \ K = recut G F H i j := by
  obtain ⟨L,q⟩ := site
  have not_join : ¬(G \ F).Reachable i j := by
    rcases (p.link apart q).2 with ⟨l,r⟩|⟨l,r⟩
    · exact fun h => apart (l.trans (h.trans r.symm))
    exact fun h => apart (l.trans (h.symm.trans r.symm))
  obtain ⟨K,r,h⟩ := pullback q not_join p
  have eq := (recut_eq g r (H := H) fun a b n => (h a b n).symm).symm
  exact ⟨K,⟨r,eq⟩,fun _ w => tracks_unique w.1.second.sub r.second.sub (w.2.trans eq.symm)⟩

theorem retarget_iff (g : Geometry G) (p : Partner G F H x y)
    (apart : ¬(G \ F).Reachable x y) (site : Site G F i j) :
    Escape G i j F 1 ↔ ∃ J, Partner G F J x y ∧ (recut G F J i j).Reachable i j := by
  constructor
  · intro h
    cases h with
    | here l =>
      obtain ⟨_,q⟩ := site
      rcases (p.link apart q).2 with ⟨a,b⟩|⟨a,b⟩
      · exact (apart (a.trans (l.trans b.symm))).elim
      exact (apart (a.trans (l.symm.trans b.symm))).elim
    | step q e =>
      obtain ⟨J,r,t⟩ := pullback p apart q
      refine ⟨J,r,?_⟩
      rw [recut_eq g q (H := J) (fun a b n => t a b (mt (same_region p apart q a).mpr n))]
      cases e with
      | here u => exact u
  rintro ⟨J,r,t⟩
  obtain ⟨K,⟨q,eq⟩,_⟩ := retarget g r apart site
  exact .step q (.here (eq.symm ▸ t))

/-- The extra site lies on a changed edge precisely when the two
complements induce different partitions, in the two-cycle case. -/
theorem changed_site (g : Geometry G) (p : Partner G F H x y)
    (a : TwoCycles G H x y) (b : TwoCycles G K x y) :
    (∃ i j, Site G H i j ∧ ¬K.Adj i j) ↔
      ¬∀ v, (G \ H).Reachable x v ↔ (G \ K).Reachable x v := by
  constructor
  · rintro ⟨i,j,⟨J,q⟩,off⟩ eq
    have d := (show (G \ K).Adj i j from ⟨q.edge,off⟩).reachable
    apply a.1
    rcases (p.symm.link a.1 q).2 with ⟨l,r⟩|⟨l,r⟩
    · exact ((eq j).mpr (((eq i).mp l).trans d)).trans r.symm
    exact ((eq i).mpr (((eq j).mp l).trans d.symm)).trans r.symm
  intro diff
  by_contra no
  have const : ∀ i j, (G \ K).Adj i j →
      ((G \ H).Reachable x i) = ((G \ H).Reachable x j) := by
    intro i j e
    apply propext
    by_contra ne
    exact no ⟨i,j,(Belt.crossing g p.symm a.1 e.1 (a.2 i) (a.2 j)).mpr ne,e.2⟩
  apply diff
  intro v
  rcases b.2 v with t|t
  · exact iff_of_true ((agrees_off const t) ▸ (Reachable.refl x)) t
  exact iff_of_false (fun h => a.1 ((agrees_off const t).symm ▸ h))
    (fun h => b.1 (h.trans t.symm))

end
end FourColor.Augment.Local.Cap

namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor Belt Partner
variable {V : Type} {G F H J K : SimpleGraph V} {x y : V}
  [Fintype V] [DecidableRel G.Adj]

/-- At each vertex at least one of the two edits keeps its old mate. -/
def DisjointEdits (F J H K : SimpleGraph V) :=
  ∀ v, (∃ i, F.Adj v i ∧ J.Adj v i) ∨ ∃ i, H.Adj v i ∧ K.Adj v i

/-- Two separately allowed edits at one mark can be made together
exactly when their changed vertex sets are disjoint. At a vertex
changed by both, each edit would have to take the third edge. -/
theorem Partner.square_iff (g : Geometry G) (p : Partner G F H x y)
    (l : Partner G J H x y) (r : Partner G F K x y) :
    Partner G J K x y ↔ DisjointEdits F J H K := by
  constructor
  · intro q v
    by_cases first : v = x
    · subst v
      exact .inl ⟨_,p.mark.1,l.mark.1⟩
    by_cases last : v = y
    · subst v
      exact .inl ⟨_,p.mark.1.symm,l.mark.1.symm⟩
    obtain ⟨a,f⟩ := p.first.hit v
    obtain ⟨b,h⟩ := p.second.hit v
    obtain ⟨c,j⟩ := l.first.hit v
    obtain ⟨d,k⟩ := r.second.hit v
    by_cases same : a = c
    · subst c
      exact .inl ⟨_,f,j⟩
    have ab : a ≠ b := by rintro rfl; exact (p.off_other f first last).2 h
    have bc : b ≠ c := by rintro rfl; exact (l.symm.off_other h first last).2 j
    rcases list_three g (p.first.sub f) (p.second.sub h) (l.first.sub j)
        ab same bc d (r.second.sub k) with rfl|rfl|rfl
    · exact ((r.off_other f first last).2 k).elim
    · exact .inr ⟨_,h,k⟩
    exact ((q.off_other j first last).2 k).elim
  intro disjoint
  refine ⟨l.first,r.second,p.edge,fun i j => ⟨fun e => ?_,fun t => ?_⟩⟩
  · rcases disjoint i with ⟨u,f,h⟩|⟨u,f,h⟩
    · exact (r.shared _ _).mp ⟨l.first.unique h e.1 ▸ f,e.2⟩
    exact (l.shared _ _).mp ⟨e.1,r.second.unique h e.2 ▸ f⟩
  exact ⟨((l.shared _ _).mpr t).1,((r.shared _ _).mpr t).2⟩

/-- Two edits followed by a new mark. The detour uses the recomputed
marked components and a single transported phase assignment. -/
theorem Partner.square_finish {i j : V} (g : Geometry G) (p : Partner G F H x y)
    (l : Partner G J H x y) (r : Partner G F K x y) (d : DisjointEdits F J H K)
    (apart : ¬(G \ J).Reachable x y) (site : Site G J i j)
    (detour : (Cap.recut G J K i j).Reachable i j) :
    Partner G J K x y ∧ Pinned G x y F J ∧ Success G J := by
  have q := (p.square_iff g l r).mpr d
  obtain ⟨L,h⟩ := site
  exact ⟨q,.tail (.single r) q.symm,
    i,j,L,h,(Cap.retarget_iff g l apart ⟨_,h⟩).mpr ⟨_,q,detour⟩⟩

end FourColor.Augment.Local
