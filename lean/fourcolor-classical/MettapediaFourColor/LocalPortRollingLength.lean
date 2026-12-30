import MettapediaFourColor.LocalPortRollingTime

/-!
# Charging the length of all walks to distinct hexagons
-/
namespace FourColor.Augment.Local.Port.Dual.Rolling
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord PlanarCuts Moment
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
attribute [local instance] Classical.propDecidable

open Wheel.Parallel Wheel.Parallel.Plate
open SimpleGraphDartRotation ExceptionalCoreOrientation ExceptionalCoreCollision ExceptionalOverlap

variable {W : Type} [Finite W] {G : SimpleGraph W} [G.LocallyFinite] {R : Data G}
  {geo : WheelGeometricDomain.Data R} {t u v : Flag G}

open Current
namespace Flag

variable {s : Starts G} {n : ℕ}

theorem seen_in {S : W → Prop} (inc : ∀ i, visited geo s.val i → S i)
    (lt : n + 2 < length geo s) :
    let a := atTime geo s.val (n+2)
    Chain G S n a.x a.y a.z := by
  induction n with
  | zero =>
    have h : G.degree s.val.z = 6 := before (geo := geo) (s := s) (i := 0) (by omega)
    have h' : G.degree (step geo s.val).z = 6 :=
      before (geo := geo) (s := s) (i := 1) (by omega)
    have h'' : G.degree (step geo (step geo s.val)).z = 6 := before lt
    exact .begin (turn geo s.val) (turn geo (step geo s.val)) s.property.1 s.property.2.1
      h h' h'' (inc _ ⟨_, .nil, .inl rfl⟩) (inc _ ⟨_, .nil, .inr (.inl rfl)⟩)
      (inc _ ⟨_, .nil, .inr (.inr rfl)⟩)
      (inc _ ⟨_, .next .nil h, .inr (.inr rfl)⟩)
      (inc _ ⟨_, .next (.next .nil h) h', .inr (.inr rfl)⟩)
  | succ n ih =>
    have eq := at_succ geo s.val (n + 2)
    have h := before lt
    change G.degree (atTime geo s.val (n+2+1)).z = 6 at h
    rw [eq] at h
    change let a := atTime geo s.val (n+2+1)
           Chain G S (n+1) a.x a.y a.z
    rw [eq]
    have mem : S (atTime geo s.val (n+2+1)).z :=
      inc _ ⟨_, travel (le_of_lt lt), .inr (.inr rfl)⟩
    rw [eq] at mem
    exact (ih (by omega)).more (turn geo _) h mem

/-- A position consists of its launch and its time, starting at
the fifth hexagon. It retains multiplicity across all walks. -/
abbrev Positions (geo : WheelGeometricDomain.Data R) :=
  Σ t : Starts G, Fin (length geo t - 4)

def visit (geo : WheelGeometricDomain.Data R) (p : Positions geo) :=
  atTime geo p.1.val (p.2.val + 4)

theorem later (p : Positions geo) {S : W → Prop}
    (inc : ∀ i, visited geo p.1.val i → S i) :
    Late G S (visit geo p).x (visit geo p).y (visit geo p).z := by
  have h := p.2.isLt
  exact ⟨p.2.val,seen_in (n := p.2.val+2) inc (by omega)⟩

def Common (geo : WheelGeometricDomain.Data R) (a b : Starts G) (i : W) :=
  visited geo a.val i ∨ visited geo b.val i

def Separated (geo : WheelGeometricDomain.Data R) :=
  ∀ a b, ¬Collision G (Common geo a b)

theorem positions (geo : WheelGeometricDomain.Data R) (safe : Separated geo) :
    ∃ f : Positions geo ↪ {v // G.degree v = 6}, ∀ p, (f p).val = (visit geo p).z := by
  let g (p : Positions geo) : {v // G.degree v = 6} :=
    ⟨(visit geo p).z, before (s := p.1) (i := p.2.val+4) (by have := p.2.isLt; omega)⟩
  have one : Function.Injective g := by
    have pair (x y : Positions geo) (eq : (visit geo x).z = (visit geo y).z) :
        visit geo x = visit geo y := by
      have l := later x (S := Common geo x.1 y.1) (fun _ h => .inl h)
      obtain ⟨_,r⟩ := later y (S := Common geo x.1 y.1) (fun _ h => .inr h)
      rw [← eq] at r
      obtain ⟨a,b⟩ := Current.unique (safe _ _) l r
      exact Flag.ext a b eq
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    have hu := u.isLt
    have hv := v.isLt
    have same : atTime geo i.val (u.val+4) = atTime geo j.val (v.val+4) :=
      pair ⟨i,u⟩ ⟨j,v⟩ (congrArg Subtype.val e)
    obtain ⟨rfl,t⟩ := time_injective (s := i) (w := j) (by omega) (by omega) same
    have h : u = v := Fin.ext (by omega)
    rw [h]
  exact ⟨⟨g,one⟩,fun _ => rfl⟩

theorem length_sum (geo : WheelGeometricDomain.Data R) (safe : Separated geo)
    [Fintype (Starts G)] :
    (∑ s : Starts G, (length geo s - 4)) ≤ Nat.card {v // G.degree v = 6} := by
  obtain ⟨f,_⟩ := positions geo safe
  have bound := Nat.card_le_card_of_injective f f.injective
  rw [Nat.card_eq_fintype_card (α := Positions geo), Fintype.card_sigma] at bound
  simpa only [Fintype.card_fin] using bound

end Flag

end
end FourColor.Augment.Local.Port.Dual.Rolling
