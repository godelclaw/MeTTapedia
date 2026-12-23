import Mettapedia.Combinatorics.WitnessRigidity.InterleavingNormal

/-!
# Sharp lower and upper envelopes of joint guarantees
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Interleaving
open Set
open scoped Classical
universe u v
variable {X : Type u} {Y : Type v}
variable {g : Tree X} {h : Tree Y} {R : X → Y → Prop}
variable {a : Profile X} {b : Profile Y} {p : X → Prop} {q : Y → Prop}
/-- Revealing one particular possible left outcome can only help the controller. -/
theorem row {x : X} (hp : Joint R g h)
    (hx : g.summary.dual (fun t => t = x)) : h.summary (R x) := by
  apply Profile.transversal.mpr
  intro q hq
  obtain ⟨_,y,rfl,hy,hr⟩ := hp.cross _ _ hx hq
  exact ⟨y,hy,hr⟩

theorem on_commitment (s : options a)
    (hp : Joint R (.reveal (inferInstance : Nonempty (member s)) (fun x => .done x.val)) h) :
    a (fun x => h.summary (R x)) := by
  apply a.mono _ s.property
  intro x hx
  exact row hp (fun hn => hn ⟨x,hx⟩ rfl)

theorem early_pair : Joint R (early a) (early b) ↔ Serial a b R := by
  refine ⟨fun hs => ?_,fun hp => serial (by simpa using hp)⟩
  cases hs with
  | left s h =>
    left
    simpa using on_commitment (R := R) (h := early b) (a := a) s h
  | right t h =>
    right
    simpa using on_commitment (R := fun y x => R x y) (h := early a) (a := b) t h.swap

theorem late_pair : Joint R (late a) (late b) ↔ Crosses a b R := by
  refine ⟨fun hs => by simpa using hs.cross,fun hc => ?_⟩
  apply Joint.seeLeft
  intro s
  apply Joint.seeRight
  intro t
  obtain ⟨x,y,hx,hy,h⟩ := hc s.val t.val s.property t.property
  exact .left ⟨x,hx⟩ (.right ⟨y,hy⟩ (.endAt h))

theorem all_realizations : Serial a b R ↔
    ∀ g h, Tree.summary g = a → Tree.summary h = b → Joint R g h := by
  constructor
  · rintro hs g h rfl rfl
    exact serial hs
  intro ht
  exact early_pair.mp (ht _ _ (early_profile _) (early_profile _))

theorem some_realization : Crosses a b R ↔
    ∃ g h, Tree.summary g = a ∧ Tree.summary h = b ∧ Joint R g h := by
  refine ⟨fun hc => ⟨_,_,late_profile a,late_profile b,late_pair.mpr hc⟩,?_⟩
  rintro ⟨g,h,rfl,rfl,hs⟩
  exact hs.cross

end Mettapedia.Combinatorics.WitnessRigidity.Interleaving
