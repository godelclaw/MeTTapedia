import MettapediaFourColor.LocalPortTurnCount

/-!
# Consecutive runs around the removed vertex

Every triangle is a face. Each adjacent pair on the rim therefore
contributes one oriented corner, and there is one fewer such corner
than spokes in every proper run.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision
open ExceptionalOverlap EvenWheelBoundaryReading
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
variable {W : Type} {G : SimpleGraph W} {R : Data G}
  {t s u : Finset W} {h x y : W} {p q r : W → Ink}

def starts (R : Data G) (s : Finset W) (x : W) :=
  (spokesIn G s x).filter (fun y => ∃ z, Corner R x y z ∧ z ∉ s)

theorem mem_starts : y ∈ starts R s x ↔ y ∈ s ∧ ∃ z, Corner R x y z ∧ z ∉ s := by
  simp only [starts,Finset.mem_filter,mem_spokesIn]
  constructor
  · exact fun a => ⟨a.1.1,a.2⟩
  rintro ⟨m,z,e,k⟩
  exact ⟨⟨m,e.1⟩,z,e,k⟩

def sector (R : Data G) (x y z : W) : ℤ := if Corner R x y z then 1 else 0

variable [G.LocallyFinite] [Finite W] {z : W} (geo : WheelGeometricDomain.Data R)
include geo

theorem one_way (c : Corner R x y z) : ¬Corner R x z y := by
  intro b
  have n := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨r,o,a,k⟩ := RimAt.start geo rfl c
  have e : r (1 + 1) = r 0 := by
    exact (corner_left_unique (show Corner R x _ y from k ▸ o.order 1) b).trans a.symm
  have h := congrArg Fin.val (o.dist e)
  simp [Fin.val_add,
    Nat.mod_eq_of_lt (show 1 + 1 < G.degree x by omega)] at h

theorem angle_split (x y z : W) : angle G x y z = sector R x y z + sector R x z y := by
  by_cases a : Corner R x y z
  · have adj := (Corner.rotate R geo.triangular a).1
    simp [angle,sector,a,a.1,a.2.1,adj,one_way geo a]
  by_cases b : Corner R x z y
  · have adj := (Corner.rotate R geo.triangular b).1
    simp [angle,sector,b,b.1,b.2.1,adj.symm,a]
  have no : ¬(G.Adj x y ∧ G.Adj x z ∧ G.Adj y z) :=
    fun h => (geo.triangle_facial _ _ _ h.1 h.2.2 h.2.1.symm).elim a b
  simp [angle,sector,a,b,no]

theorem prev (e : G.Adj x y) : ∃ z, Corner R x y z := by
  have n := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨r,o,a⟩ := RimAt.around geo rfl e
  exact ⟨_,by simpa only [neg_add_cancel,a] using o.order (-1)⟩

theorem row (x y : W) (s : Finset W) :
    ∑ z ∈ s, sector R x y z = side G x y - (if ∃ z, Corner R x y z ∧ z ∉ s then 1 else 0) := by
  by_cases a : G.Adj x y
  · obtain ⟨u,l⟩ := prev geo a
    have eq (z) : Corner R x y z ↔ z = u :=
      ⟨fun h => corner_right_unique h l,by rintro rfl; exact l⟩
    by_cases m : u ∈ s <;> simp [sector,side,eq,a,m]
  have no (z) : ¬Corner R x y z := fun e => a e.1
  simp [sector,side,no,a]

theorem by_runs (s : Finset W) (x : W) :
    turns G s x = 2 * ((spokesIn G s x).card - (starts R s x).card : ℤ) := by
  have count : (∑ y ∈ s, ∑ z ∈ s, sector R x y z) =
      (spokesIn G s x).card - ((starts R s x).card : ℤ) := by
    have eq : starts R s x = s.filter (fun y => ∃ z, Corner R x y z ∧ z ∉ s) :=
      by ext; simp only [mem_starts,Finset.mem_filter]
    simp [row geo,Finset.sum_sub_distrib,sides,eq]
  unfold turns
  simp only [angle_split geo,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun y z => sector R x z y),count]
  omega

theorem measure (s : Finset W) (x : W) : weight G s x =
    6 - (spokesIn G s x).card - 2 * ((starts R s x).card : ℤ) := by
  rw [weight,by_runs geo]
  omega

variable [DecidableEq W]

theorem add (h : x ∉ s) :
    total G (Insert.insert x s) = total G s + 6 - 6 * (starts R s x).card := by
  rw [increment G h,by_runs geo]
  omega

variable [Fintype W]

omit [DecidableEq W] in
theorem line (x y : W) :
    ∑ z, angle G x y z = 2 * side G x y := by
  have one : ∑ z, sector R x y z = side G x y := by
    simpa using row geo x y Finset.univ
  have two : ∑ z, sector R x z y = side G x y := by
    by_cases a : G.Adj x y
    · have n := geo.minimum_degree x
      have : NeZero (G.degree x) := ⟨by omega⟩
      obtain ⟨r,o,j⟩ := RimAt.around geo rfl a
      have l : Corner R x (r 1) y := by simpa only [zero_add,j] using o.order 0
      have eq (z) : Corner R x z y ↔ z = r 1 :=
        ⟨fun h => corner_left_unique h l,by rintro rfl; exact l⟩
      simp [sector,side,eq,a]
    have no (z) : ¬Corner R x z y := fun e => a e.2.1
    simp [sector,side,no,a]
  simp only [angle_split geo,Finset.sum_add_distrib,one,two,two_mul]

theorem between (s : Finset W) (x : W) :
    (∑ y ∈ s, ∑ z ∈ sᶜ, angle G x y z) = 2 * ((starts R s x).card : ℤ) := by
  have eq : turns G s x + (∑ y ∈ s, ∑ z ∈ sᶜ, angle G x y z) =
      2 * ((spokesIn G s x).card : ℤ) := by
    unfold turns
    rw [← Finset.sum_add_distrib]
    simp only [Finset.sum_add_sum_compl,line geo,← Finset.mul_sum,sides]
  rw [by_runs geo] at eq
  omega

theorem same_runs (s : Finset W) (x : W) :
    (starts R s x).card = (starts R sᶜ x).card := by
  have m := between geo sᶜ x
  rw [compl_compl,Finset.sum_comm] at m
  have n := between geo s x
  have u : (∑ y ∈ s, ∑ z ∈ sᶜ, angle G x y z) =
      ∑ y ∈ s, ∑ z ∈ sᶜ, angle G x z y :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => angle_swap _ _ _ _
  omega

end
end FourColor.Augment.Local.Port.Dual.Moment.Pentads.Curvature
