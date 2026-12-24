import MettapediaFourColor.LocalPortMomentApply
import MettapediaFourColor.LocalPortEightWing

/-!
# Both ends of a high edge cannot use an unpaid five on the same side

Suppose the rim around a five reads y, x, a, t, b. The two high
centres are x and y. If a and b are both fives with no second high
neighbour, t has degree five or six. At five it needs a high neighbour,
but both available slots touch a or b. At six it has three consecutive
fives, so the opposite spoke admits a repair.
-/

namespace FourColor.Augment.Local.Port.Wheel
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24FaceOrbitIncidence ReferenceEvenWheelExclusion
open MinimalExceptionalEmbedding (rotation)
open EvenWheelBoundaryReading (Index petal)
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
local instance cornerRefEq (A : Type*) : DecidableEq A := Classical.typeDecidableEq A
local instance cornerRefAdj {W : Type*} (H : SimpleGraph W) : DecidableRel H.Adj :=
  Classical.decRel _
attribute [-instance]
  GoertzelV24RetainedVertexRotationSplice.retainedVertexFintype
  GoertzelV24SeamFaceArcPartition.hitPointFintype

local instance cornerRefN {W : Type*} [Finite W] (H : SimpleGraph W) (v : W) :
    Fintype (H.neighborSet v) :=
  Fintype.ofFinite _

variable {B : Type} [Fintype B] [DecidableEq B] (A : Hypermap B)
  (small : A.MinimalCounterExample) (pt : B)

local instance cornerRefF : Fintype (OrbitFace (original A small pt).toRotationSystem) :=
  Fintype.ofFinite _

local notation "G" => dualGraph A small pt

local notation "R" => rotation (original A small pt) (native A small pt)
open FourColor.Augment.Local.Port.Dual Moment ExceptionalCoreOrientation ExceptionalCoreCollision


private theorem three_at_six {h : Face (original A small pt)}
    {r : Fin 6 → Face (original A small pt)} (row : RimAt R h r)
    (a : (G).degree (r 0) = 5) (b : (G).degree (r 1) = 5) (c : (G).degree (r 2) = 5) :
    False := by
  obtain ⟨_,start⟩ := Moment.Native.supply (original A small pt) (native A small pt) (row.spoke 4)
  obtain ⟨q,_,ok⟩ := Moment.Triangle.three
    (Native.geometry (original A small pt) (native A small pt))
    row a b c (fun _ f => Moment.Native.disks _ _ f)
    (fun _ _ f => Moment.Native.rim_disk _ _ f (by decide +kernel)) start
  exact Moment.Native.impossible (original A small pt) (native A small pt) q ok

private theorem rim_collision {p : Face (original A small pt)}
    {z : Fin 5 → Face (original A small pt)} (row : RimAt R p z)
    (five : (G).degree p = 5) (y : 7 ≤ (G).degree (z 0)) (x : 7 ≤ (G).degree (z 1))
    (a : (G).degree (z 2) = 5) (left : Budget.fee G (z 1) (z 2) = 0)
    (b : (G).degree (z 4) = 5) (right : Budget.fee G (z 0) (z 4) = 0) : False := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  have tri := geo.triangular
  have noX : ¬ (G).Adj (z 3) (z 1) := row.no_chord geo 3 1 (by decide) (by decide)
  have noY : ¬ (G).Adj (z 3) (z 0) := row.no_chord geo 3 0 (by decide) (by decide)
  have forceX {v} (h : 7 ≤ (G).degree v) (e : (G).Adj (z 2) v) : v = z 1 := by
    by_contra ne
    have pay := Budget.fee_one G a (row.edge tri 1).symm x e h (Ne.symm ne)
    omega
  have forceY {v} (h : 7 ≤ (G).degree v) (e : (G).Adj (z 4) v) : v = z 0 := by
    by_contra ne
    have pay := Budget.fee_one G b (show (G).Adj (z 4) (z 0) from row.edge tri 4) y e h (Ne.symm ne)
    omega
  have low : (G).degree (z 3) < 7 :=
    lt_of_not_ge fun h => row.dist.ne (by decide : (3 : Fin 5) ≠ 1)
      (forceX h (row.edge tri 2))
  have read {k : ℕ} [NeZero k] (d : (G).degree (z 3) = k) :
      ∃ r : Fin k → Face (original A small pt), RimAt R (z 3) r ∧
        r 0 = z 4 ∧ r 1 = p ∧ r (1+1) = z 2 := by
    have one : Corner R p (z 4) (z 3) := row.order 3
    have two : Corner R p (z 3) (z 2) := row.order 2
    obtain ⟨r,s,e,f⟩ := RimAt.start geo d (Corner.rotate _ tri (Corner.rotate _ tri one))
    refine ⟨r,s,e,f,?_⟩
    have l := s.order 1
    rw [f] at l
    exact corner_left_unique l (Corner.rotate _ tri two)
  have least : 5 ≤ (G).degree (z 3) := geo.minimum_degree _
  rcases (show (G).degree (z 3) = 5 ∨ (G).degree (z 3) = 6 by omega) with d|d
  · obtain ⟨r,s,e,f,g⟩ := read d
    change r 2 = z 2 at g
    obtain ⟨u,adj,hi⟩ := high_neighbour A small pt _ d
    obtain ⟨i,rfl⟩ := s.covers adj
    have block (j : Fin 5) (h : 7 ≤ (G).degree (r j))
        (j0 : j = 0 ∨ j = 1 ∨ j = 2) : False := by
      rcases j0 with rfl|rfl|rfl
      · rw [e,b] at h; omega
      · rw [f,five] at h; omega
      rw [g,a] at h; omega
    fin_cases i
    · exact block 0 hi (.inl rfl)
    · exact block 1 hi (.inr (.inl rfl))
    · exact block 2 hi (.inr (.inr rfl))
    · have h : (G).Adj (r 2) (r 3) := s.edge tri 2
      rw [g] at h
      exact noX (forceX hi h ▸ (show (G).Adj (z 3) (r 3) from s.spoke 3))
    have h : (G).Adj (r 0) (r 4) := (s.edge tri 4).symm
    rw [e] at h
    exact noY (forceY hi h ▸ (show (G).Adj (z 3) (r 4) from s.spoke 4))
  obtain ⟨r,s,e,f,g⟩ := read d
  change r 2 = z 2 at g
  exact three_at_six A small pt s (by rw [e,b]) (by rw [f,five]) (by rw [g,a])

private theorem oriented_collision {x y p a b : Face (original A small pt)}
    (p5 : (G).degree p = 5) (xh : 7 ≤ (G).degree x) (yh : 7 ≤ (G).degree y)
    (corner : Corner R p x y)
    (ax : (G).Adj x a) (ap : (G).Adj p a) (da : (G).degree a = 5)
    (la : Budget.fee G x a = 0)
    (by' : (G).Adj y b) (bp : (G).Adj p b) (db : (G).degree b = 5)
    (lb : Budget.fee G y b = 0) : False := by
  have geo := Native.geometry (original A small pt) (native A small pt)
  obtain ⟨z,row,rfl,rfl⟩ := RimAt.start geo p5 corner
  obtain ⟨i,rfl⟩ := row.covers ap
  obtain ⟨j,rfl⟩ := row.covers bp
  have ia : i = 2 := by
    by_contra ne
    have iz : i ≠ 0 := by intro e; subst i; omega
    exact row.no_chord geo 1 i (Ne.symm ne)
      ((by decide +kernel : ∀ k : Fin 5, k ≠ 0 → k+1 ≠ 1) i iz) ax
  have jb : j = 4 := by
    by_contra ne
    have jo : j ≠ 1 := by intro e; subst j; omega
    exact row.no_chord geo 0 j (Ne.symm jo)
      ((by decide +kernel : ∀ k : Fin 5, k ≠ 4 → k+1 ≠ 0) j ne) by'
  subst i j
  exact rim_collision A small pt row p5 yh xh da la db lb

theorem single_edge {x y : Face (original A small pt)}
    (xh : 7 ≤ (G).degree x) (yh : 7 ≤ (G).degree y) (xy : (G).Adj x y)
    (low : Budget.score G x = 8) (low' : Budget.score G y = 8) :
    Budget.contacts G x = 1 := by
  have one := Budget.one G x y xy yh
  by_contra ne
  obtain ⟨⟨z,xz,yz,zh⟩,⟨p,xp,yp,p5⟩,l⟩ := eight_wing A small pt xh yh xy low (by omega)
  have two : 2 ≤ Budget.contacts G y := by
    unfold Budget.contacts
    exact Finset.one_lt_card.mpr
      ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,xh⟩,xy⟩,
       z,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,zh⟩,yz.symm⟩,xz.ne⟩
  obtain ⟨a,ax,ap,da,la⟩ := l p xp yp p5
  obtain ⟨b,by',bp,db,lb⟩ := (eight_wing A small pt yh xh xy.symm low' two).2.2 p yp xp p5
  have geo := Native.geometry (original A small pt) (native A small pt)
  rcases geo.triangle_facial _ _ _ xp.symm xy yp with c|c
  · exact oriented_collision A small pt p5 xh yh c ax ap da la by' bp db lb
  exact oriented_collision A small pt p5 yh xh c by' bp db lb ax ap da la

end
end FourColor.Augment.Local.Port.Wheel
