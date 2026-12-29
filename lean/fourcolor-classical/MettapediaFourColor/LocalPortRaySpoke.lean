import MettapediaFourColor.LocalPortRayBranch

/-! # At most one missing endpoint per adjacent vertex of induced degree two -/

namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
open SimpleGraph Mettapedia.GraphTheory.FourColor
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
open FourColor.Augment.Local.Port.Height.Flood (Fives)
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable

variable {d : ℕ} [NeZero d] {W : Type} {G : SimpleGraph W} {R : Data G}
  {b c h p q t u v x y z : W} {s : Finset W} {r : Fin d → W}
variable [Fintype W] [G.LocallyFinite] (geo : WheelGeometricDomain.Data R)

def twos (G : SimpleGraph W) (s : Finset W) :=
  s.filter (fun q => (spokesIn G s q).card = 2)

omit [Fintype W] [G.LocallyFinite] in
theorem mem_twos : q ∈ twos G s ↔ q ∈ s ∧ (spokesIn G s q).card = 2 :=
  Finset.mem_filter

omit [Fintype W] [G.LocallyFinite] in
theorem pair (a : p ∈ s) (b : t ∈ s) (u : G.Adj q p) (v : G.Adj q t) (w : p ≠ t) :
    2 ≤ (spokesIn G s q).card :=
  Finset.one_lt_card.mpr ⟨_,mem_spokesIn.mpr ⟨a,u⟩,_,mem_spokesIn.mpr ⟨b,v⟩,w⟩

omit [Fintype W] [G.LocallyFinite] in
theorem neighbour (k : Together G s) (many : 6 < s.card) (m : p ∈ s)
    (small : (spokesIn G s p).card ≤ 5) :
    ∃ q ∈ s, G.Adj p q ∧ 2 ≤ (spokesIn G s q).card := by
  classical
  by_contra! no
  have cov : s ⊆ Insert.insert p (spokesIn G s p) := by
    refine k _ ⟨p,m,Finset.mem_insert_self _ _⟩ ?_
    intro q l t n e
    rcases Finset.mem_insert.mp l with rfl|a
    · exact Finset.mem_insert_of_mem (mem_spokesIn.mpr ⟨n,e⟩)
    obtain ⟨u,v⟩ := mem_spokesIn.mp a
    by_cases b : p = t
    · subst t; exact Finset.mem_insert_self _ _
    exact (not_le_of_gt (no q u v) (pair m n v.symm e b)).elim
  have := (Finset.card_le_card cov).trans (Finset.card_insert_le _ _)
  omega

variable (sub : s ⊆ Fives G) (closed : Closed G s) (clear : Clear R s)
include geo sub closed clear
theorem first (a : p ∈ s) (b : q ∈ s) (e : G.Adj p q) (f : Fork G s q) :
    1 ≤ (places G s p).card := by
  obtain ⟨w,o,rfl⟩ := RimAt.around geo (Finset.mem_filter.mp (sub a)).2 e
  apply Finset.card_pos.mpr
  by_cases k : w 1 ∈ s
  · have u : w 4 ∉ s := fun l => clear a (o.add 4) l b k
    exact ⟨_,reach geo sub closed clear a b f e u (o.spoke _) (o.edge geo.triangular 4).symm⟩
  exact ⟨_,reach geo sub closed clear a b f e k (o.spoke _) (o.edge geo.triangular 0)⟩

omit clear in
theorem bend (a : p ∈ s) (b : q ∈ s) (e : G.Adj p q)
    (many : 2 ≤ (spokesIn G s q).card)
    (free : ∀ t ∈ s, G.Adj p t → G.Adj q t → False) :
    1 ≤ (places G s p).card := by
  obtain ⟨w,o,ax⟩ := RimAt.around geo (Finset.mem_filter.mp (sub b)).2 e.symm
  subst p
  have l : G.Adj (w 0) (w 1) := o.edge geo.triangular 0
  have v : G.Adj (w 0) (w 4) := (o.edge geo.triangular 4).symm
  have a1 : w 1 ∉ s := fun u => free _ u l (o.spoke 1)
  have a4 : w 4 ∉ s := fun u => free _ u v (o.spoke 4)
  have mid : w 2 ∈ s ∨ w 3 ∈ s := by
    classical
    by_contra! no
    have low : spokesIn G s q ⊆ {w 0} := by
      intro x m
      obtain ⟨u,y⟩ := mem_spokesIn.mp m
      obtain ⟨i,rfl⟩ := o.covers y
      fin_cases i
      · exact Finset.mem_singleton_self _
      · exact (a1 u).elim
      · exact (no.1 u).elim
      · exact (no.2 u).elim
      exact (a4 u).elim
    have := Finset.card_le_card low
    rw [Finset.card_singleton] at this
    omega
  apply Finset.card_pos.mpr
  rcases mid with u|u
  · exact ⟨w 1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,closed b (o.spoke 1) a1,a,
      l.symm,q,b,w 2,u,(o.spoke 1).symm,o.edge geo.triangular 1,e,o.spoke 2,
      fun h => (by decide : (0 : Fin 5) ≠ 2) (o.dist h)⟩⟩
  exact ⟨w 4,Finset.mem_filter.mpr ⟨Finset.mem_univ _,closed b (o.spoke 4) a4,a,
    v.symm,q,b,w 3,u,(o.spoke 4).symm,(o.edge geo.triangular 3).symm,e,o.spoke 3,
    fun h => (by decide : (0 : Fin 5) ≠ 3) (o.dist h)⟩⟩

theorem shortage (a : p ∈ s) (b : q ∈ s) (e : G.Adj p q)
    (many : 2 ≤ (spokesIn G s q).card) :
    2 - (places G s p).card ≤ (spokesIn G (twos G s) p).card := by
  by_cases f : Fork G s q
  · have u := first geo sub closed clear a b e f
    by_cases v : ∀ t ∈ s, G.Adj p t → G.Adj q t → Fork G s t
    · have := two geo sub closed clear ⟨a,q,b,e,f,v⟩
      omega
    push Not at v
    obtain ⟨t,m,h,j,nf⟩ := v
    have := pair a b h.symm j.symm e.ne
    unfold Fork at nf
    have one : 0 < (spokesIn G (twos G s) p).card :=
      Finset.card_pos.mpr ⟨t,mem_spokesIn.mpr ⟨mem_twos.mpr ⟨m,by omega⟩,h⟩⟩
    omega
  unfold Fork at f
  have twoq : q ∈ twos G s := mem_twos.mpr ⟨b,by omega⟩
  have one : 0 < (spokesIn G (twos G s) p).card :=
    Finset.card_pos.mpr ⟨q,mem_spokesIn.mpr ⟨twoq,e⟩⟩
  by_cases v : ∀ t ∈ s, G.Adj p t → G.Adj q t → False
  · have := bend geo sub closed a b e many v
    omega
  push Not at v
  obtain ⟨t,m,h,j,_⟩ := v
  by_cases find : Fork G s t
  · have := first geo sub closed clear a m h find
    omega
  have := pair a b h.symm j.symm e.ne
  unfold Fork at find
  exact (Nat.sub_le _ _).trans (pair twoq (mem_twos.mpr ⟨m,by omega⟩) e h j.ne)


end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature.Ray
