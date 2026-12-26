import MettapediaFourColor.LocalPortBridgeTrack

/-!
# Matchings built from whole blocks

Each block has two end columns on each side of a five-column
centre. Match the four end columns vertically. In the centre
the five vertices 16, 17, 18, 21 and 20 have partners outside
their pentagon.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
open SimpleGraph Barrier
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
variable {V : Type} {K A B C : SimpleGraph V} {W : Finset V}
  {S T : V → Prop} {x y i j k b q : V}

namespace Track
variable {n : ℕ} {u v : Fin n} {a d : Fin 36}

variable (r : Layout K W n)

structure Pattern where
  partner : Fin 36 → Fin 36
  back : Function.Involutive partner
  along : ∀ a, forward a (partner a) ∨ forward (partner a) a

def start : Pattern where
  partner := ![1,0,3,2,5,4,7,6,9,8,13,15,16,10,17,11,12,14,19,18,24,22,21,27,20,26,25,23,
    29,28,31,30,33,32,35,34]
  back := by unfold Function.Involutive; decide
  along := by intro a; unfold forward; fin_cases a <;> decide

def assign (f : Fin n → Pattern) : SimpleGraph V where
  Adj x y := ∃ i a, x = r.loc (i,a) ∧ y = r.loc (i,(f i).partner a)
  symm := by
    constructor
    rintro x y ⟨i,a,rfl,rfl⟩
    exact ⟨i,(f i).partner a,rfl,by rw [(f i).back a]⟩
  loopless := by
    constructor
    rintro x ⟨i,a,rfl,e⟩
    exact ((r.lines i a i ((f i).partner a)).mpr (.inl ⟨rfl,(f i).along a⟩)).ne e

theorem pair (f : Fin n → Pattern) (i : Fin n) (a : Fin 36) :
    (assign r f).Adj (r.loc (i,a)) (r.loc (i,(f i).partner a)) :=
  ⟨i,a,rfl,rfl⟩

theorem valid (f : Fin n → Pattern) : OutsidePair K (assign r f) W := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro x y ⟨i,a,rfl,rfl⟩
    exact (r.lines i a i _).mpr (.inl ⟨rfl,(f i).along a⟩)
  · rintro x y z ⟨i,a,rfl,rfl⟩ ⟨j,b,e,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (r.loc.injective e)
    rfl
  · rintro x y ⟨i,a,rfl,rfl⟩
    exact (r.all _).mpr ⟨_,rfl⟩
  intro i h
  obtain ⟨⟨j,a⟩,rfl⟩ := (r.all i).mp h
  exact ⟨_,pair r f j a⟩

def first := assign r (fun _ => start)

theorem initial : Initial (chain r) (first r) := by
  constructor
  intro i B s
  have t (a) (z : span i a) := s (i := r.loc (block i,a)) ⟨a,rfl,z⟩ _
    (pair r (fun _ => start) (block i) a)
  change (wall r i).fixed B
  unfold wall
  unfold span at t
  split
  · exact ⟨⟨t 3 (by split <;> omega),t 0 (by split <;> omega)⟩,
      t 7 (by split <;> omega),t 4 (by split <;> omega)⟩
  exact ⟨⟨t 31 (by split <;> omega),t 28 (by split <;> omega)⟩,
    t 35 (by split <;> omega),t 32 (by split <;> omega)⟩

end Track

end
end FourColor.Augment.Local.Port.Dual.Moment.Phase.Region.Splice.Bridge
