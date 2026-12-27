import MettapediaFourColor.LocalPortHaloBelt

/-!
# Two disks joined along an antiprism belt

Both scores decouple at the upper bound. The two individual
maximisers are compatible, because neither takes a rim vertex.
Every actual four-colouring has to disagree with that choice
when the lap length is prime to three.
-/
namespace FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
open SimpleGraph Mettapedia.GraphTheory.FourColor
open FourColor.Augment.Local.Port.Ring
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
attribute [local instance] Classical.propDecidable
open LowFaces EndPiece
variable {I : Type} {s : Equiv.Perm I} {i j : I}

open Place

abbrev Site (I : Type) := Bool × Place I

inductive Rail (s : Equiv.Perm I) : Site I → Site I → Prop
  | disk (b) {i j} (e : Step s i j) : Rail s (b,i) (b,j)
  | cross (i : I) : Rail s (false,u i) (true,u i)
  | diag (i : I) : Rail s (false,u (s i)) (true,u i)

def band (s : Equiv.Perm I) : SimpleGraph (Site I) where
  Adj a b := a ≠ b ∧ (Rail s a b ∨ Rail s b a)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Rail.edge {a b : Site I} (e : Rail s a b) (move : ∀ i, s i ≠ i) :
    (band s).Adj a b := by
  refine ⟨?_,.inl e⟩
  cases e with
  | cross | diag => simp
  | disk _ k =>
    have off : ∀ i, i ≠ s i := fun i => (move i).symm
    cases k <;> simp [off]

def chosen (s : Equiv.Perm I) (f : Site I → ℕ) :=
  ∀ ⦃a b⦄, (band s).Adj a b → f a + f b ≤ 1

def marked (z : Site I) : ℕ := center z.2

theorem marks (s : Equiv.Perm I) : chosen s marked := by
  have one : ∀ {i j}, Rail s i j → marked i + marked j ≤ 1 := by
    intro i j e
    cases e with
    | disk _ k => exact standard s k
    | cross | diag => exact Nat.zero_le 1
  intro i j e
  exact e.2.elim one (fun k => by rw [add_comm]; exact one k)

theorem chosen.side {f : Site I → ℕ} (a : chosen s f) (move : ∀ i, s i ≠ i) (b : Bool) :
    Picks s (fun t => f (b,t)) := fun _ _ e => a ((Rail.disk b e).edge move)

theorem belt {w : Site I → Ink} (a : Vertex.Proper (band s) w) (move : ∀ i, s i ≠ i) :
    Belt s (fun i => w (false,u i)) (fun i => w (true,u i)) :=
  ⟨fun i => a ((Rail.disk false (.uu i)).edge move),
    fun i => a ((Rail.disk true (.uu i)).edge move),fun i => a ((Rail.cross i).edge move),
    fun i => a ((Rail.diag i).edge move)⟩

variable [Fintype I] [Nonempty I] {f : Site I → ℕ}

def total (d : Bool) (f : Site I → ℕ) :=
  score d (fun i => f (false,i)) + score d (fun i => f (true,i))

theorem chosen.upper (a : chosen s f) (move : ∀ i, s i ≠ i) (d : Bool) :
    total d f ≤ total d (marked (I := I)) :=
  Nat.add_le_add ((a.side move false).bound d) ((a.side move true).bound d)

theorem chosen.only (a : chosen s f) (move : ∀ i, s i ≠ i) (d : Bool)
    (top : total d (marked (I := I)) ≤ total d f) : f = marked := by
  have hi := a.side move false
  have lo := a.side move true
  have x := hi.bound d
  have y := lo.bound d
  change score d (center : Place I → ℕ) + score d (center : Place I → ℕ) ≤
    score d (fun i => f (false,i)) + score d (fun i => f (true,i)) at top
  have p := hi.unique d (by omega)
  have q := lo.unique d (by omega)
  funext z
  rcases z with ⟨_|_,i⟩
  · exact congrFun p i
  exact congrFun q i

def inkSet (w : Site I → Ink) (k : Ink) (i : Site I) : ℕ := if w i = k then 1 else 0

omit [Fintype I] [Nonempty I] in
theorem independent {w : Site I → Ink} (ok : Vertex.Proper (band s) w) (k : Ink) :
    chosen s (inkSet w k) := by
  intro i j e
  have u := ok e
  unfold inkSet
  split_ifs with a b <;> first | exact (u (a.trans b.symm)).elim | decide

theorem shortfall {w : Site I → Ink} (ok : Vertex.Proper (band s) w) (move : ∀ i, s i ≠ i)
    {n : ℕ} (lap : (s ^ n) i = i) (gap : n % 3 ≠ 0) (k : Ink) (d : Bool) :
    total d (inkSet w k) < total d (marked (I := I)) := by
  by_contra! h
  have eq := (independent ok k).only move d h
  obtain ⟨j,l|l⟩ := (belt ok move).all lap gap k
  · have := congrFun eq (false,u j)
    simp [inkSet,marked,center,l] at this
  have := congrFun eq (true,u j)
  simp [inkSet,marked,center,l] at this
end
end FourColor.Augment.Local.Port.Dual.Moment.Chamber.SideBit.Junction.Halo
