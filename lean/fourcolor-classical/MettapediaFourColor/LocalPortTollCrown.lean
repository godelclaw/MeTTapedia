import MettapediaFourColor.LocalPortTollPairsSeen
import MettapediaFourColor.LocalPortTollPairs

/-!
# Two aligned views supply the same disk in either orientation
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Port.Wheel.Parallel Plate
variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W}

def Direct (R : Data G) : Prop := ∃ P : Plate, P.Contract ∧ ∃ z, P.Chart R z

omit [Finite W] in
theorem Direct.front (h : Direct R) : Supplies R := by
  obtain ⟨P,t,z,a⟩ := h
  exact ⟨P,t,z,.inl a⟩

omit [Finite W] in
theorem Direct.back (h : Direct (reflect R)) : Supplies R := by
  obtain ⟨P,t,z,a⟩ := h
  exact ⟨P,t,z,.inr a⟩

variable {k : ℕ} [NeZero k] {l : Fin k → W}

omit [Finite W] in
theorem rev (h : RimAt R x l) (j : Fin k) :
    RimAt (reflect R) x (fun i => l (j - i)) := by
  constructor
  · intro i n e
    exact sub_right_inj.mp (h.dist e)
  · intro v e
    obtain ⟨i,rfl⟩ := h.covers e
    exact ⟨j-i,by rw [sub_sub_cancel]⟩
  intro i
  apply reflect_corner.mpr
  have t := h.order (j - (i+1))
  rwa [show j - (i+1) + 1 = j - i by abel] at t

omit [Finite W] in
theorem reversed : atEdge G (fun i => l (0 - i)) 0 = (atEdge G l 0).flip := by
  unfold atEdge view View.flip tags
  congr 1 <;> congr 3 <;> abel_nf

theorem raw5 {d : ℕ} (e : min d 7 = 5) : d = 5 := by omega
theorem raw6 {d : ℕ} (e : min d 7 = 6) : d = 6 := by omega

theorem fork {r : Fin 7 → W} {s : Fin 6 → W} (geo : WheelGeometricDomain.Data R)
    (dx : G.degree x = 7) (dy : G.degree y = 6)
    (a : RimAt R x r) (b : RimAt R y s) (h : r 0 = y) (k : s 0 = x)
    (matchup : (atEdge G r 0).spoke (atEdge G s 0)) : Direct R := by
  subst y
  obtain ⟨m,n,_,_,cases⟩ := matchup
  have m' : G.degree (r 1) = 6 := raw6 m
  have n' : G.degree (r 6) = 5 := raw5 n
  rcases cases with ⟨f,g⟩|⟨f,l,g⟩|⟨f,u,v,w⟩
  · exact ⟨_,Fork.repair,Fork.supply geo a b k dx dy m' (raw5 f) n' (raw5 g)⟩
  · exact ⟨_,Bent.repair,Bent.supply geo a b k dx dy m' (raw5 f) (raw6 l) n' (raw5 g)⟩
  exact ⟨_,Wrap.repair,Wrap.supply geo a b k dx dy m' (raw5 f) n' (raw6 u) (raw6 v) (raw6 w)⟩

theorem crown (geo : WheelGeometricDomain.Data R) (closed : ¬Supplies R)
    (dx : G.degree x = 7) (dy : G.degree y = 6) (edge : G.Adj x y) :
    ¬enters (read R x y) (read R y x) := by
  obtain ⟨r,a,h,p⟩ := rows geo dx edge
  obtain ⟨s,b,k,q⟩ := rows geo dy edge.symm
  rw [p,q]
  rintro (t|t)
  · exact closed (fork geo dx dy a b h k t).front
  apply closed
  apply Direct.back
  apply fork (reflect_geo geo) dx dy (rev a 0) (rev b 0) (by simpa using h) (by simpa using k)
  rwa [reversed,reversed]

end

end FourColor.Augment.Local.Straight.Surround.Toll
