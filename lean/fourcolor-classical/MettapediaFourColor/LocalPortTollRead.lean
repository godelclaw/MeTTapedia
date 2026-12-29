import MettapediaFourColor.LocalPortMomentRim
import MettapediaFourColor.LocalPortToll

/-!
# Two readings of a shared corner
-/
namespace FourColor.Augment.Local.Straight.Surround.Toll
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap
open Port.Dual.Moment Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

variable {W : Type} {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {x y : W} {n m : ℕ} [NeZero n] [NeZero m] {r : Fin n → W} {s : Fin m → W}

def tags (G : SimpleGraph W) [G.LocallyFinite] (r : Fin n → W) : Rim n :=
  fun i => min (G.degree (r i)) 7

def atEdge (G : SimpleGraph W) [G.LocallyFinite] (r : Fin n → W) (i : Fin n) :=
  view (tags G r) i

theorem at_add (i : Fin n) :
    atEdge G (fun j => r (j + i)) 0 = atEdge G r i := by
  unfold atEdge view tags
  congr 1 <;> congr 3 <;> abel_nf

/-- Orient the rim outwards and start at the specified edge. -/
def Reads (R : Data G) (x y : W) (v : View) :=
  ∃ (k : ℕ) (_ : NeZero k) (t : Fin k → W),
    G.degree x = k ∧ RimAt R x t ∧ t 0 = y ∧ atEdge G t 0 = v

def read (R : Data G) (x y : W) : View :=
  if h : ∃ v, Reads R x y v then h.choose else ⟨0,0,0,0,0,0,0,0⟩

theorem unique (hr : RimAt R x r) (hs : RimAt R x s)
    (len : n = m) (root : r 0 = s 0) : atEdge G r 0 = atEdge G s 0 := by
  subst m
  have eq : r = s := by
    funext j
    cases n with
    | zero => exact Fin.elim0 j
    | succ k =>
      induction j using Fin.induction with
      | zero => exact root
      | succ i ih =>
        have e := hr.order i.castSucc
        rw [ih] at e
        have h := corner_left_unique e (hs.order _)
        rw [Fin.coeSucc_eq_succ] at h
        exact h
  rw [eq]

theorem observe (size : G.degree x = n) (hr : RimAt R x r) (i : Fin n) :
    read R x (r i) = atEdge G r i := by
  have h : ∃ v, Reads R x (r i) v :=
    ⟨_,n,‹NeZero n›,_,size,hr.add i,by simp,rfl⟩
  rw [read,dite_eq_left h]
  obtain ⟨k,_,s,u,l,p,q⟩ := h.choose_spec
  rw [← q,← at_add (G := G) (r := r) i]
  exact unique l (hr.add i) (u.symm.trans size) (by simpa using p)

theorem rows [Finite W] (geo : WheelGeometricDomain.Data R) (size : G.degree x = n)
    (edge : G.Adj x y) :
    ∃ r : Fin n → W, RimAt R x r ∧ r 0 = y ∧ read R x y = atEdge G r 0 := by
  obtain ⟨r,h,rfl⟩ := RimAt.around geo size edge
  exact ⟨r,h,rfl,observe size h _⟩

theorem reading [Finite W] (geo : WheelGeometricDomain.Data R) (edge : G.Adj x y) :
    Reads R x y (read R x y) := by
  have pos := geo.minimum_degree x
  have : NeZero (G.degree x) := ⟨by omega⟩
  obtain ⟨r,h,z,b⟩ := rows geo rfl edge
  exact ⟨_,inferInstance,r,rfl,h,z,b.symm⟩

omit [G.LocallyFinite] in
theorem previous (hr : RimAt R x r) (i : Fin n) : Corner R x (r i) (r (i-1)) := by
  have e := hr.order (i-1)
  rwa [sub_add_cancel] at e

theorem meet_first (tri : Triangular R) (hr : RimAt R x r) (hs : RimAt R y s)
    (h : r 0 = y) (k : s 0 = x) : r 1 = s (-1) := by
  have f := (hr.order 0).rotate R tri
  have e := previous hs 0
  rw [zero_add,h] at f
  rw [zero_sub,k] at e
  exact corner_right_unique (f.rotate R tri) e

/-- The extra site seen across a sector is identical from its two ends. -/
theorem corner_tip {z : W} (tri : Triangular R) (c : Corner R x z y)
    (hs : RimAt R y s) (k : s 0 = x) (hr : RimAt R z r) (h : r 0 = x) :
    s (-2) = r 2 := by
  have eq : s (-1) = z := by
    have e := previous hs 0
    rw [zero_sub,k] at e
    exact corner_right_unique e ((c.rotate R tri).rotate R tri)
  have eq' : r 1 = y := by
    have e := hr.order 0
    rw [zero_add,h] at e
    exact corner_left_unique e (c.rotate R tri)
  have e := previous hs (-1)
  have f := hr.order 1
  rw [eq,show -(1 : Fin m) - 1 = -2 by rw [sub_eq_add_neg, ← neg_add,one_add_one_eq_two]] at e
  rw [eq',one_add_one_eq_two] at f
  exact corner_left_unique (e.rotate R tri) f

end

end FourColor.Augment.Local.Straight.Surround.Toll
