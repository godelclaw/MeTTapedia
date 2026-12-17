import MettapediaFourColor.LocalClockParity

/-! Record the actual trajectory on each exterior triangle. -/
namespace FourColor.Augment.Local.Clock
open SimpleGraph Mettapedia.GraphTheory.FourColor SimpleGraphDartRotation
open GoertzelV24TwoEdgeCutMinimality
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {G : SimpleGraph V} {R : V → V → V} {i j k l m x y : V}
  {d : V → V → Ink}

def number (a : Ink) : ℕ := (if a.1 = 0 then 0 else 2) + (if a.2 = 0 then 0 else 1)

theorem number_small (a : Ink) : number a < 4 :=
  (show ∀ x : Ink, number x < 4 by decide +kernel) _

theorem number_inj (a b : Ink) : number a = number b → a = b :=
  (show ∀ x y : Ink, number x = number y → x = y by decide +kernel) _ _

def beyond (i j k l m x : V) := x ≠ i ∧ x ≠ j ∧ x ≠ k ∧ x ≠ l ∧ x ≠ m

theorem again (z : beyond i j k l m x) : beyond l m i j k x := by unfold beyond at *; tauto

theorem meets (p : Paint G R i j k l m d)
    (e : G.Adj x y) (a : (d x y).1 = 1) (b : (d x (R x y)).1 = 1) :
    island G R d l k x y ↔ island G R d l k x (R x y) := by
  rw [(closed G R d l k).glue e]
  exact (closed G R d l k).step e a ((p.glue e) ▸ b)

variable [Fintype V] [DecidableRel G.Adj]
def same (G : SimpleGraph V) [DecidableRel G.Adj] (R : V → V → V) (k l x : V)
    (d : V → V → Ink) : Bool :=
  decide (∃ z, G.Adj x z ∧ island G R d l k x z)

theorem common (g : Geometry G) (r : Rho G R) (h : Paint G R i j k l m d)
    (e : G.Adj x y) (a : (d x y).1 = 1) :
    same G R k l x d = true ↔ island G R d l k x y := by
  rw [same,decide_eq_true_iff]
  refine ⟨?_,fun u => ⟨_,e,u⟩⟩
  rintro ⟨z,f,q⟩
  have b := keepO h q
  obtain ⟨s,t,u⟩ := r.three g e
  rcases list_three g e (r.near e) (r.near (r.near e))
      (r.away e).symm s.symm t.symm z f with rfl|rfl|rfl
  · exact q
  · exact (meets h e a b).mpr q
  unfold back at u
  have c := meets h f b (by rw [u]; exact a)
  rw [u] at c
  exact c.mp q

theorem step_number (g : Geometry G) (r : Rho G R) (h : Paint G R i j k l m d)
    (away : beyond i j k l m x) (e : G.Adj x y) :
    advanceWord (same G R k l x d) (number (d x y)) =
      number (tick G R i j k l m d x y) := by
  have n : ¬hub i j k l m x y := by unfold hub; unfold beyond at away; tauto
  have z : (d x y).1 = 0 ∨ (d x y).1 = 1 :=
    (show ∀ b : F2, b = 0 ∨ b = 1 by decide) _
  rcases z with z|z
  · rw [tick,show ((d x y).2 + (if hub i j k l m x y ∨
        island G R d l k x y then 0 else 1) : F2) = _ from zero_rule h n z]
    exact (show ∀ b : Bool, ∀ a : Ink, a.1 = 0 →
      advanceWord b (number a) = number (a.2+1,a.1) by decide +kernel) _ _ z
  simp only [tick,n,false_or,← common g r h e z]
  exact (show ∀ b : Bool, ∀ a : Ink, a.1 = 1 →
    advanceWord b (number a) = number (a.2 + (if b = true then 0 else 1),a.1)
    by decide +kernel) _ _ z

def travel (G : SimpleGraph V) (R : V → V → V) :
    ℕ → V → V → V → V → V → (V → V → Ink) → V → V → Ink
  | 0, _, _, _, _, _, d => d
  | n+1, i, j, k, l, m, d => travel G R n l m i j k (tick G R i j k l m d)

def record (G : SimpleGraph V) (R : V → V → V) :
    ℕ → V → V → V → V → V → (V → V → Ink) → V → V → ℕ
  | 0, _, _, _, _, _, _, _, _ => 0
  | n+1, i, j, k, l, m, d, x, y =>
    (if number (d x y) = 0 then 1 else 0) +
      2 * record G R n l m i j k (tick G R i j k l m d) x y

variable [DecidableEq V] (D : Data G)
  (sphere : BridgelessSphericalCubicMapData D.toRotationSystem)

include sphere in
theorem tape (g : Geometry G) (nt : ¬TaitColorable G) (p : Rim G (around D) i j k l m)
    (b : Paint G (around D) i j k l m d) (z : beyond i j k l m x) (n : ℕ) :
    ∃ t : List Bool, t.length = n ∧ ∀ y, G.Adj x y →
      run t (number (d x y)) = (number (travel G (around D) n i j k l m d x y),
        record G (around D) n i j k l m d x y) := by
  induction n generalizing i j k l m d with
  | zero => exact ⟨[],rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨t,e,u⟩ := ih p.step.step.step (turn D sphere g p b nt) (again z)
    refine ⟨same G (around D) k l x d :: t,by rw [List.length_cons,e],fun y s => ?_⟩
    rw [run,step_number g (around_rho D sphere g) b z s,u y s,travel,record]

include sphere in
theorem record_glue (g : Geometry G) (nt : ¬TaitColorable G) (p : Rim G (around D) i j k l m)
    (b : Paint G (around D) i j k l m d) (n : ℕ) (e : G.Adj x y) :
    record G (around D) n i j k l m d x (around D x y) =
      record G (around D) n i j k l m d y x := by
  induction n generalizing i j k l m d with
  | zero => rfl
  | succ n ih =>
    rw [record,record,b.glue e,ih p.step.step.step (turn D sphere g p b nt)]
end
end FourColor.Augment.Local.Clock
