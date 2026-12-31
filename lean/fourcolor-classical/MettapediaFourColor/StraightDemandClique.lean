import MettapediaFourColor.StraightDemandMinimal

/-!
# A shortfall with no separated requests is a clique

Two nonadjacent pentagons touching a third are two steps apart on
its rim. The intermediate neighbour must be high, by the pair rule.
Hence adjacency is transitive on the group if high neighbours do
not see separated requests.
-/
namespace FourColor.Augment.Local.Straight.Surround.Pay.Singles
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap EvenWheelBoundaryReading
open Port.Height.Flood Port.Wheel.Parallel Port.Dual Port.Dual.Moment
open Port.Wheel.Parallel.Junction Plate Hinge.Branch Station
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open Port.Wheel Parallel Ternary

variable {W : Type} [Fintype W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  (geo : WheelGeometricDomain.Data R) {p a b k x h e c f : W}
  {S T U : Finset W}

def Near (G : SimpleGraph W) [G.LocallyFinite] (T : Finset W) :=
  ∀ ⦃h⦄, 7 ≤ G.degree h → ∀ ⦃a b⦄, a ∈ T → b ∈ T →
    ReachHigh G a h → ReachHigh G b h → a ≠ b → G.Adj a b

def Complete (G : SimpleGraph W) (T : Finset W) :=
  ∀ ⦃a b⦄, a ∈ T → b ∈ T → a ≠ b → G.Adj a b

include geo in
omit [Fintype W] in
theorem between [Finite W] (safe : PairChecks R)
    (dp : G.degree p = 5) (da : G.degree a = 5) (db : G.degree b = 5)
    (pa : G.Adj p a) (pb : G.Adj p b) (ne : a ≠ b) (far : ¬G.Adj a b) :
    ∃ h, 7 ≤ G.degree h ∧ G.Adj a h ∧ G.Adj b h := by
  obtain ⟨r,row,rfl⟩ := RimAt.around geo dp pa
  obtain ⟨i,rfl⟩ := row.covers pb
  have sep := (rim_adj geo row 0 i).not.mp far
  have mid : i = 2 ∨ i = 3 := by
    have d : i ≠ 0 := fun h => ne (by rw [h])
    fin_cases i <;> first | decide | contradiction
  rcases mid with rfl|rfl
  · exact ⟨r 1,partners geo safe dp row 4 da db,
      row.edge geo.triangular 0,(row.edge geo.triangular 1).symm⟩
  exact ⟨r 4,partners geo safe dp row 2 db da,
    (row.edge geo.triangular 4).symm,row.edge geo.triangular 3⟩

include geo in
theorem Least.clique (s : Least G T) (safe : PairChecks R)
    (low : ∀ p ∈ T, G.degree p = 5) (near : Near G T) : Complete G T := by
  classical
  intro p q hp hq diffpq
  by_contra far
  let U := T.filter (fun a => p = a ∨ G.Adj p a)
  have inc : U ⊆ T := Finset.filter_subset _ _
  have top : p ∈ U := Finset.mem_filter.mpr ⟨hp,Or.inl rfl⟩
  have out : q ∉ U := fun m => (Finset.mem_filter.mp m).2.elim diffpq far
  have lt : U.card < T.card := Finset.card_lt_card ⟨inc,fun t => out (t hq)⟩
  obtain ⟨v,u,w⟩ := s.crossing inc ⟨p,top⟩ lt
  obtain ⟨dv,a,ma,av⟩ := member.mp u
  obtain ⟨_,b,mb,bv⟩ := member.mp w
  obtain ⟨hb,fresh⟩ := Finset.mem_sdiff.mp mb
  have ab := near dv (inc ma) hb av bv (fun eq => fresh (eq ▸ ma))
  have pb : G.Adj p b := by
    rcases (Finset.mem_filter.mp ma).2 with rfl|pa
    · exact ab
    have diff : p ≠ b := fun eq => fresh (eq ▸ top)
    by_contra no
    obtain ⟨h,d,ph,bh⟩ := between geo safe (low a (inc ma)) (low p hp) (low b hb)
      pa.symm ab diff no
    exact no (near d hp hb (.inl ph) (.inl bh) diff)
  exact fresh (Finset.mem_filter.mpr ⟨hb,.inr pb⟩)

theorem one_unit (p : h ∈ accounts G T) : 1 ≤ budget G T := by
  have high := (member.mp p).1
  have le : G.degree h - 6 ≤ budget G T := Finset.single_le_sum (f := fun v => G.degree v - 6)
    (fun _ _ => Nat.zero_le _) p
  omega

theorem two_units (p : h ∈ accounts G T) (q : k ∈ accounts G T) (room : Space G h k) :
    2 ≤ budget G T := by
  classical
  rcases room with ne|d
  · have sub : ({h,k} : Finset W) ⊆ accounts G T :=
      Finset.insert_subset_iff.mpr ⟨p,Finset.singleton_subset_iff.mpr q⟩
    have le : (∑ v ∈ ({h,k} : Finset W), (G.degree v - 6)) ≤ budget G T :=
      Finset.sum_le_sum_of_subset sub
    simp [ne] at le
    have := (member.mp p).1
    have := (member.mp q).1
    omega
  have le : G.degree h - 6 ≤ budget G T := Finset.single_le_sum (f := fun v => G.degree v - 6)
    (fun _ _ => Nat.zero_le _) p
  omega

theorem three_units (r : x ∈ accounts G T) (p : h ∈ accounts G T) (q : k ∈ accounts G T)
    (xh : Space G x h) (hk : Space G h k) (kx : Space G k x)
    (split : x ≠ h ∨ h ≠ k) : 3 ≤ budget G T := by
  classical
  have high := (member.mp r).1
  have dh := (member.mp p).1
  have dk := (member.mp q).1
  have sub : ({x,h,k} : Finset W) ⊆ accounts G T :=
    Finset.insert_subset_iff.mpr ⟨r, Finset.insert_subset_iff.mpr
      ⟨p,Finset.singleton_subset_iff.mpr q⟩⟩
  have le : (∑ v ∈ ({x,h,k} : Finset W), (G.degree v - 6)) ≤ budget G T :=
    Finset.sum_le_sum_of_subset sub
  by_cases a : h = k
  · subst k
    have diff := split.resolve_right (by simp)
    have := hk.resolve_left (by simp)
    simp [diff] at le
    omega
  by_cases b : x = h
  · subst x
    have := xh.resolve_left (by simp)
    simp [a] at le
    omega
  by_cases c : x = k
  · subst x
    have := kx.resolve_left (by simp)
    simp [a] at le
    omega
  simp [a,b,c] at le
  omega

end
end FourColor.Augment.Local.Straight.Surround.Pay.Singles
