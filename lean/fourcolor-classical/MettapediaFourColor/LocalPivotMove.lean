import MettapediaFourColor.LocalPivotSites

/-!
A link is sufficient as well as necessary. Transport the common mark
along one walk on each side. The first matching stays fixed. A possible
final exchange is made on the component of just one of the new ends.
-/
namespace FourColor.Augment.Local
open SimpleGraph Mettapedia.GraphTheory.FourColor
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 2048
attribute [local instance] Classical.propDecidable
variable {V : Type} {G F H K : SimpleGraph V} {x y i j : V} {f k : Sym2 V → Ink}
  {a : Ink}

theorem tracks_unique (s : F ≤ G) (r : H ≤ G) (e : G \ F = G \ H) : F = H := by
  ext i j
  have t := congrArg (fun M : SimpleGraph V => M.Adj i j) e
  change (G.Adj i j ∧ ¬F.Adj i j) = (G.Adj i j ∧ ¬H.Adj i j) at t
  exact ⟨fun b => Classical.byContradiction fun c =>
    ((Iff.of_eq t).mpr ⟨s b,c⟩).2 b, fun b => Classical.byContradiction fun c =>
    ((Iff.of_eq t).mp ⟨r b,c⟩).2 b⟩

theorem Partner.track (p : Partner G F H x y) :
    tracks G (duet F H) (0,1) = G \ F := by rw [tracks,p.first_track]

variable [Fintype V] [DecidableRel G.Adj]

theorem Partner.split (p : Partner G F H x y) (g : Geometry G)
    (nt : ¬ TaitColorable G) : ¬(G \ F).Reachable x y := by
  rw [← p.track]
  exact (p.flow g).apart g nt (by decide)

theorem Single.site (s : Single G x y f) (g : Geometry G)
    (full : Full G F) (z : a ≠ 0) (e : tracks G f a = G \ F)
    (apart : ¬(G \ F).Reachable x y) : Site G F x y := by
  have eq : inkPair G f a = F := tracks_unique (fun _ _ h => h.1) full.sub e
  have none : ∀ i, i = x ∨ i = y → ∀ j, G.Adj i j → f s(i,j) ≠ a := by
    intro i d j ij r
    have m : (inkPair G f a).Adj i j := ⟨ij,.inr r⟩
    have n : (inkPair G f a).Adj x y := ⟨s.edge,.inl ((s.zero _ _ s.edge).mpr rfl)⟩
    rw [eq] at m n
    apply z
    rw [← r]; apply (s.zero _ _ ij).mpr
    rcases d with rfl|rfl
    · rw [full.unique m n]
    rw [full.unique m n.symm,Sym2.eq_swap]
  obtain ⟨v,_,d,_,n,_,_⟩ := arms g s.edge.symm
  obtain ⟨l,t,r,_⟩ := s.balance_of_apart g (by rwa [e]) z none d n.symm rfl
  have keep : inkPair G l a = F := tracks_unique (fun _ _ h => h.1) full.sub (r.trans e)
  have miss := none y (.inr rfl) _ d
  obtain ⟨c,h,u,v⟩ := (show ∀ a b : Ink, ∃ c : Ink, c ≠ 0 ∧ c ≠ b ∧ a ≠ c
    by decide +kernel) a (f s(y,v))
  exact ⟨_,keep ▸ t.partner g z miss.symm h u v⟩

theorem Partner.move (p : Partner G F H x y) (g : Geometry G)
    (apart : ¬(G \ F).Reachable x y) (b : F.Adj i j)
    (l : (G \ F).Reachable x i) (r : (G \ F).Reachable y j) : Site G F i j := by
  by_cases same : H.Adj i j
  · rcases Sym2.eq_iff.mp ((p.shared _ _).mp ⟨b,same⟩) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,p⟩
    exact ⟨_,p.rev⟩
  have a : duet F H s(i,j) = (0,1) := by rw [duet_read,ite_eq_left b,ite_eq_right same]
  have sub : G \ F ≤ G := fun _ _ h => h.1
  obtain ⟨_,d⟩ := thread_of_reachable g sub (0,1) l.symm
  obtain ⟨_,t⟩ := thread_of_reachable g sub (0,1) r
  rw [← p.track] at d t
  obtain ⟨s,h⟩ := (p.flow g).move g (by decide) (p.first.sub b) a d t
  exact s.site g p.first (by decide) (h.trans p.track)
    (fun path => apart ((l.trans path).trans r.symm))

theorem Partner.sites (p : Partner G F H x y) (g : Geometry G)
    (apart : ¬(G \ F).Reachable x y) : Site G F i j ↔ Link G F x y i j := by
  constructor
  · rintro ⟨_,t⟩
    exact p.link apart t
  rintro ⟨b,⟨h,d⟩|⟨h,d⟩⟩
  · exact p.move g apart b h d
  obtain ⟨_,z⟩ := p.move g apart b.symm h d
  exact ⟨_,z.rev⟩

end
end FourColor.Augment.Local
