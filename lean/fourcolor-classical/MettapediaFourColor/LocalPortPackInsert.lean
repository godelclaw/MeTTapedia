import MettapediaFourColor.LocalPortPackOffers

/-!
# Keeping a singleton through nested insertions

Given a protected colour, each new site avoids it and its two inputs.
The inputs can themselves be the results of earlier insertions.
A repeated expression gives the same colour wherever it is used.
The protected colour survives exactly at copies of the original site.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Packs
open SimpleGraph Mettapedia.GraphTheory.FourColor RimWord
open Fin.NatCast
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink}
  {n : ℕ} [NeZero n] {z : Fin n → W} {t : Pattern n}

/-- The order on colours uses the first bit as the low bit. -/
def spare (x y c : Ink) : Ink :=
  if 0 ∉ [x,y,c] then 0
  else if (1,0) ∉ [x,y,c] then (1,0)
  else if (0,1) ∉ [x,y,c] then (0,1)
  else (1,1)

theorem avoids (x y c : Ink) :
    spare x y c ≠ x ∧ spare x y c ≠ y ∧ spare x y c ≠ c :=
  (show ∀ x y c : Ink, spare x y c ≠ x ∧ spare x y c ≠ y ∧ spare x y c ≠ c
    by decide +kernel) x y c

inductive Site
  | base (i : Fin 5)
  | add (a b : Site)
  deriving DecidableEq

namespace Site
variable {a b : Site} {v : Word 5} {k : Fin 5} {c : Ink}

def value (v : Word 5) (c : Ink) : Site → Ink
  | base i => v i
  | add x y => spare (value v c x) (value v c y) c

def points : Site → Site → Bool
  | base i, base j => decide (i + 1 = j)
  | add x y, z => decide (x = z ∨ y = z)
  | _, _ => false

def joins (a b : Site) := a.points b || b.points a

theorem points_ne (pr : Proper v) (e : a.points b) : value v c a ≠ value v c b := by
  cases a with
  | base i =>
    cases b with
    | base j =>
      have : i + 1 = j := of_decide_eq_true e
      subst j
      exact pr i
    | add _ _ => contradiction
  | add x y =>
    obtain ⟨l,r,_⟩ := avoids (value v c x) (value v c y) c
    rcases (of_decide_eq_true e : x = b ∨ y = b) with rfl|rfl
    · exact l
    exact r

theorem ne (pr : Proper v) (e : a.joins b) : value v c a ≠ value v c b := by
  rcases Bool.or_eq_true_iff.mp e with l|r
  · exact points_ne pr l
  exact Ne.symm (points_ne pr r)

theorem reserved (single : ∀ i, v i = v k → i = k) :
    value v (v k) a = v k ↔ a = base k := by
  cases a with
  | base i =>
    exact ⟨fun h => congrArg base (single i h), fun h => congrArg v (base.inj h)⟩
  | add x y =>
    exact ⟨fun h => ((avoids _ _ _).2.2 h).elim,fun h => nomatch h⟩

end Site

def Link.compatible (z : Fin n → Site) : Link n → Bool
  | .none => true
  | .edge a b => (z a).joins (z b)
  | .fold a b => decide (z a = z b)

def Pattern.uses (t : Pattern n) (z : Fin n → Site) :=
  t.extra.compatible z ∧ (∀ i, z (t.core i) = .base i) ∧ ∀ j, (z j).joins (z (j + 1))

instance (t : Pattern n) (z : Fin n → Site) : Decidable (t.uses z) := by
  unfold Pattern.uses
  infer_instance

variable {v : Word 5} {k : Fin 5} {sites : Fin n → Site}

omit [NeZero n] in
theorem Link.follows (pr : Proper v) {a : Link n} (e : a.compatible sites) (c : Ink) :
    a.test (Site.value v c ∘ sites) := by
  cases a with
  | none => rfl
  | edge _ _ => exact decide_eq_true (Site.ne pr e)
  | fold i j => exact decide_eq_true (congrArg (Site.value v c) (of_decide_eq_true e))

/-- The input colours may be any full proper colouring of the pentagon. -/
theorem Pattern.extend (h : t.uses sites) (pr : Proper v) (all : Full v)
    (single : ∀ i, v i = v k → i = k) :
    let w := Site.value v (v k) ∘ sites
    w ∘ t.core = v ∧ Proper w ∧ t.permits w ∧
      ∀ j, w j = v k ↔ sites j = .base k := by
  let w := Site.value v (v k) ∘ sites
  have keep : w ∘ t.core = v := by
    funext j
    simp only [w,Function.comp_apply,h.2.1,Site.value]
  refine ⟨keep,fun j => Site.ne pr (h.2.2 j),?_,fun _ => Site.reserved single⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Link.follows pr h.1 _,decide_eq_true ?_⟩
  change Proper (w ∘ t.core) ∧ Full (w ∘ t.core)
  rw [keep]
  exact ⟨pr,all⟩

end
end FourColor.Augment.Local.Port.Dual.Moment.Packs
