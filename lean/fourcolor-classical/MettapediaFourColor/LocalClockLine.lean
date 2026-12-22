import MettapediaFourColor.AugmentTait
import MettapediaFourColor.LocalClockTape
import MettapediaFourColor.LocalClockTriangle

/-! A conserved mark at each returning exterior vertex. -/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

def scan : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (0,0,0,0,0)
  | n+1 =>
    let a := scan n
    (1+2*a.2.2.1,2*a.2.2.2.1,2*a.2.2.2.2,2*a.1,2*a.2.1)

def sumAt [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℕ) (x : V) : F2 :=
  ∑ y ∈ G.neighborFinset x, mark (w x y) (w y x)

variable [Fintype V] [DecidableRel G.Adj]

theorem star (g : Geometry G) (r : Rho G R) (w : V → V → ℕ)
    (glue : ∀ ⦃x y⦄, G.Adj x y → w x (R x y) = w y x) (e : G.Adj x y) :
    sumAt G w x =
      mark (w x y) (w x (R x y)) +
        (mark (w x (R x y)) (w x (back R x y)) + mark (w x (back R x y)) (w x y)) := by
  obtain ⟨a,b,c⟩ := r.three g e
  have f := r.near e
  have h : G.Adj x (back R x y) := r.near f
  have q : G.neighborFinset x = {y,R x y,back R x y} := by
    ext z
    rw [mem_neighborFinset,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨list_three g e f h (r.away e).symm a.symm b.symm z,by
      rintro (rfl|rfl|rfl) <;> assumption⟩
  rw [sumAt,q,Finset.sum_insert (by simp [(r.away e).symm,a.symm]),
    Finset.sum_insert (by simp [b.symm]),Finset.sum_singleton,
    ← glue e,← glue f,← glue h,c]
  rfl

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem rim_read (g : Geometry G) (nt : ¬TaitColorable G) (p : Rim G (around D) i j k l m)
    (b : Paint G (around D) i j k l m d) (n : ℕ) :
    let w := record G (around D) n i j k l m d
    (w m l,w i m,w j i,w k j,w l k) = scan n ∧
      ∀ ⦃x y⦄, hub i j k l m x y → w x y = 2^n-1 := by
  induction n generalizing i j k l m d with
  | zero => exact ⟨rfl,fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨v,u⟩ := ih p.step.step.step (turn D sphere g p b nt)
    constructor
    · simp only [record,b.gap,b.mi,b.ij,b.jk,b.kl,scan,← v]
      simp [number]
    intro x y t
    rw [record,b.centre t,u (hub_turn.mpr t),pow_succ]
    have z : 0 < 2^n := by positivity
    have a : number 0 = 0 := rfl
    rw [a,ite_eq_left rfl]
    omega

include sphere in
theorem exterior_even (g : Geometry G) (nt : ¬TaitColorable G)
    (p : Rim G (around D) i j k l m) (b : Paint G (around D) i j k l m d)
    (away : beyond i j k l m x)
    (backHere : ∀ y, G.Adj x y → travel G (around D) 10 i j k l m d x y = d x y) :
    sumAt G (record G (around D) 10 i j k l m d) x = 0 := by
  let R := around D
  have r := around_rho D sphere g
  obtain ⟨y,e⟩ := (show ∃ y, G.Adj x y by
    obtain ⟨y,h⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset x).card by
      rw [card_neighborFinset_eq_degree]
      exact ((degree_instance_independent x _ _).trans (g.incidentDegree x)).symm ▸
        (by decide : 0 < (3 : ℕ)))
    exact ⟨_,(mem_neighborFinset _ _ _).mp h⟩)
  have f := r.near e
  have h : G.Adj x (back R x y) := r.near f
  obtain ⟨l',len,A⟩ := tape D sphere g nt p b away 10
  have B (z) (w : G.Adj x z) : (run l' (number (d x z))).1 = number (d x z) := by
    rw [A _ w,backHere z w]
  have C (z) (w : G.Adj x z) : number (d x z) ≠ number (d x (R x z)) := by
    intro q
    have u := number_inj _ _ q
    unfold R at u
    rw [b.glue w] at u
    rcases Sym2.eq_iff.mp (b.sound w u) with a|a
    · exact away.2.2.2.1 a.1
    exact away.2.2.2.2 a.1
  have z := C _ h
  unfold R at z
  rw [(r.three g e).2.2] at z
  have result := triangle _ len _ _ _ (number_small _) (number_small _) (number_small _)
    (C _ e) z.symm (C _ f) (B _ e) (B _ f) (B _ h)
  rw [A _ e,A _ f,A _ h] at result
  rw [star g r _ (fun _ _ => record_glue D sphere g nt p b 10) e]
  exact result
end
end FourColor.Augment.Local.Clock
