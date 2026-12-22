import Mettapedia.Combinatorics.WitnessRigidity.PlaneJump

/-!
# A flag of ideals allowing steps of dimension two
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Plane
open Finset Module Peirce Mettapedia.Combinatorics.WitnessRigidity.Flag
open scoped Classical

variable {V Y : Type*} [AddCommGroup V] [Module F V] [AddCommGroup Y] [Module F Y]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

def Stable (K : Submodule F V) (B : V →ₗ[F] V →ₗ[F] V) : Prop :=
  ∀ d ∈ K, ∀ x, B x d ∈ K

def read (K : Submodule F V) (B : V →ₗ[F] V →ₗ[F] V) (x : V) :=
  K.mkQ (value B x)

def product (T : Submodule F V) (B : V →ₗ[F] V →ₗ[F] V) :
    V →ₗ[F] V →ₗ[F] (V ⧸ T) where
  toFun x := T.mkQ.comp (B x)
  map_add' x y := by
    ext z
    simp only [map_add,LinearMap.comp_apply,LinearMap.add_apply]
  map_smul' t x := by
    ext z
    simp only [map_smul,RingHom.id_apply,LinearMap.comp_apply,LinearMap.smul_apply]

theorem Stable.blind (a : Stable K B) (h : ∀ x y, B x y = B y x) :
    Blind K (read K B) := by
  intro x d i
  have t (v : V) (p : v ∈ K) : K.mkQ v = 0 := (Submodule.Quotient.mk_eq_zero K).mpr p
  simp only [read,value,map_add,LinearMap.add_apply,h d x,t _ i,t _ (a _ i x),
    t _ (a _ i d),add_zero]

theorem refines (a : T ≤ K) (B : V →ₗ[F] V →ₗ[F] V) :
    Refines (read T B) (read K B) := by
  intro x y g
  unfold read at *
  rw [← sub_eq_zero,← map_sub] at g ⊢
  exact (Submodule.Quotient.mk_eq_zero K).mpr (a ((Submodule.Quotient.mk_eq_zero T).mp g))

theorem first (B : V →ₗ[F] V →ₗ[F] V) {d : V} (t : d ∉ T) : Gain (read T B) d := by
  obtain ⟨l,u⟩ := dual (mt (Submodule.Quotient.mk_eq_zero T).mp t)
  change l (T.mkQ d) = 1 at u
  exact (quadratic (l.comp T.mkQ) B (d := d) (show l (T.mkQ d) ≠ 0 by rw [u];exact one_ne_zero)).refine
    (fun _ _ g => congrArg l g)

theorem second (h : ∀ x y, B x y = B y x) (t : Two K (product T B)) (x : V)
    (A : Finset (V ⧸ T)) (i : ∀ d ∈ K, read T B (x+d) ∈ A) : 4 ≤ #A := by
  apply t.four (fun a b => congrArg T.mkQ (h a b)) T.mkQ x
  intro d j
  have e := i d j
  unfold read value at e
  rw [map_add] at e
  exact e

/-- Descend from the entire space in steps of codimension one or two.
In a two-dimensional layer require two independent square values there. -/
inductive Layers (B : V →ₗ[F] V →ₗ[F] V) : Submodule F V → Prop where
  | start : Layers B ⊤
  | step {K T : Submodule F V} : Layers B K → T ≤ K → Stable T B →
      finrank F K ≤ finrank F T + 2 →
      (finrank F K = finrank F T + 2 → Two K (product T B)) → Layers B T

theorem Layers.stable (p : Layers B K) : Stable K B := by
  cases p with
  | start => exact fun _ _ _ => Submodule.mem_top
  | step _ _ a _ _ => exact a

variable [Fintype V]

theorem Layers.wide (p : Layers B K) (h : ∀ x y, B x y = B y x) :
    Wide K (read K B) := by
  induction p with
  | start => exact Flag.start _
  | step l a s b t ih =>
    exact jump a b ih (l.stable.blind h) (s.blind h) (refines a B)
      (fun _ _ v => first _ v) (fun u => second h (t u))

theorem finish (w : Wide ⊥ (read ⊥ B)) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  have r : Refines (value B) (read ⊥ B) := fun _ _ e => congrArg (⊥ : Submodule F V).mkQ e
  have t := (w ⊤).trans (r.mono ⊤)
  rw [visible,inf_eq_right.mpr bot_le,finrank_bot,tsub_zero,finrank_top] at t
  simpa [points] using t

theorem Layers.sharp (p : Layers B ⊥) (h : ∀ x y, B x y = B y x) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := finish (p.wide h)

theorem ideal (s : Smaller V) (h : ∀ x y, B x y = B y x) (i : Stable K B)
    (r : finrank F K = 2) (t : Two K B) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  have n : K ≠ ⊥ := fun q => by rw [q,finrank_bot] at r; omega
  apply finish
  apply jump bot_le (by rw [r,finrank_bot]) (s.project n h) (i.blind h)
    ((show Stable ⊥ B from by
      intro d j x
      rw [show d = 0 from j,map_zero]
      exact Submodule.zero_mem _).blind h)
    (refines bot_le B) (fun _ _ v => first _ v)
  intro _ x A j
  have z : Function.Injective (⊥ : Submodule F V).mkQ :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_mkQ _)
  let G := (points K).image (fun d => value B (x+d))
  have p := t.four h LinearMap.id x (A := G) (fun _ v => mem_image_of_mem _ (mem_points.mpr v))
  have a : G.image (⊥ : Submodule F V).mkQ ⊆ A := by
    intro b q
    obtain ⟨y,l,rfl⟩ := mem_image.mp q
    obtain ⟨d,k,rfl⟩ := mem_image.mp l
    exact j d (mem_points.mp k)
  exact p.trans ((card_image_of_injective G z).symm.le.trans (card_le_card a))

end Mettapedia.Combinatorics.WitnessRigidity.Plane
