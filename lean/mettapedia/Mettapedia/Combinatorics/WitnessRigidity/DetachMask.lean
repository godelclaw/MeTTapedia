import Mettapedia.Combinatorics.WitnessRigidity.DetachLetter

/-!
# Freezing a set of coordinates

The set of legal outputs with a given set of letters fixed at zero
is the population on which we iterate the single-letter argument.
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Detach
open scoped Classical Pointwise
open Module Cross Cross.Ternary SumFactor
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq I]
  {d : Y} {L : Word I →ₗ[F] Y} {B : Word I →ₗ[F] Word I →ₗ[F] Y} {i j : I}

def values (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y)
    (S : Finset I) := eval d L B '' {x | legal x ∧ ∀ j ∈ S, x j = 0}

omit [DecidableEq I] in
theorem origin (d : Y) (L : Word I →ₗ[F] Y) (B : Word I →ₗ[F] Word I →ₗ[F] Y) (S : Finset I) :
    d ∈ values d L B S := by
  refine ⟨0,⟨fun _ => ?_,fun _ _ => rfl⟩,by simp [eval]⟩
  change (0 : F × F) ≠ (1,2) ∧ (0 : F × F) ≠ (2,1)
  decide

variable [Fintype I] {S : Finset I}

theorem separate (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) (S : Finset I) :
    let C := values d L B (insert i S)
    Disjoint (pos (piece L B i) + C) (neg (piece L B i) + C) := by
  intro C
  apply Set.disjoint_left.mpr
  intro z hz gz
  obtain ⟨_,⟨u,hu,rfl⟩,_,⟨x,⟨hx,ex⟩,rfl⟩,rfl⟩ := Set.mem_add.mp hz
  obtain ⟨_,⟨v,hv,rfl⟩,_,⟨y,⟨hy,ey⟩,rfl⟩,e⟩ := Set.mem_add.mp gz
  have a := ex i (by simp)
  have b := ey i (by simp)
  exact sep _ ((slot_valid hx a u).mpr hu) _ (mt (slot_valid hy b v).mp hv)
    (by rw [split sep q a,split sep q b]; exact e.symm)

theorem standalone (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) : Disjoint (pos (piece L B i)) (neg (piece L B i)) := by
  apply Set.disjoint_left.mpr
  intro x a b
  exact Set.disjoint_left.mp (separate sep q ∅)
    (Set.mem_add.mpr ⟨x,a,d,origin d L B _,rfl⟩)
    (Set.mem_add.mpr ⟨x,b,d,origin d L B _,rfl⟩)

theorem decompose (sep : ∀ x, legal x → ∀ y, ¬legal y → eval d L B x ≠ eval d L B y)
    (q : quietAt L B i) (n : i ∉ S) :
    values d L B S = pos (piece L B i) + values d L B (insert i S) := by
  ext w
  rw [Set.mem_add]
  constructor
  · rintro ⟨p,⟨a,t⟩,rfl⟩
    let x := Function.update p i 0
    let z : Letter := ((p i).1 + (p i).2,(p i).1)
    have h : legal x := by
      intro j
      by_cases m : j = i
      · simp [x,m]; decide
      simpa [x,m] using a j
    have e : x i = 0 := by simp [x]
    have b : x + slot i z = p := by
      funext j
      by_cases m : j = i
      · simp [slot,z,m,e]
      simp [slot,x,m]
    have f : ∀ j ∈ insert i S, x j = 0 := by
      intro j hj
      by_cases m : j = i
      · exact m ▸ e
      simpa [x,m] using t j (by simpa [m] using hj)
    exact ⟨_,⟨z,(slot_valid h e z).mp (by rwa [b]),rfl⟩,_,⟨x,⟨h,f⟩,rfl⟩,
      (split sep q e z).symm.trans (congrArg (eval d L B) b)⟩
  rintro ⟨_,⟨z,hz,rfl⟩,_,⟨x,⟨hx,ex⟩,rfl⟩,rfl⟩
  have e := ex i (by simp)
  refine ⟨_,⟨(slot_valid hx e z).mpr hz,?_⟩,split sep q e z⟩
  intro j hj
  have m : j ≠ i := fun t => n (t ▸ hj)
  simp [slot,m,ex j (Finset.mem_insert_of_mem hj)]

end Mettapedia.Combinatorics.WitnessRigidity.Detach
