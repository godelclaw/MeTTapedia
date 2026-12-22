import Mettapedia.Combinatorics.WitnessRigidity.MinorQuadratic

/-!
# Build ideal chains from arbitrary certified block dimensions
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.Minor
open Finset Module Peirce
open scoped Classical
open Jet Mass Tensor

variable {n k : ℕ}

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]
  {K T : Submodule F V} {B : V →ₗ[F] V →ₗ[F] V}

theorem advance (v : Traced B K n)
    (a : T ≤ K) (s : Plane.Stable K B) (h : ∀ x y, B x y = B y x)
    (d : finrank F K = finrank F T + k) (p : Law k) : Traced B T (n+k) := by
  obtain ⟨E,v⟩ := v
  obtain ⟨U,R,u,r⟩ := section_maps a d
  obtain ⟨G,g⟩ := extend E U
  let H := restriction B U R
  let D := mixed B E U R
  have t : ∀ x y, H x y = H y x := fun x y => congrArg (R ∘ T.mkQ) (h (U x) (U y))
  refine ⟨G,layer v _ (restrict a) (old a h s E U G u g) D H (fun x => p H t _) ?_⟩
  intro x t w e
  have b (i : Point k) :
      R (Plane.read T B (G (join x i))) =
        R (Plane.read T B (E x)) + Plane.quad (LinearMap.id + D x) H i := by
    simp only [Plane.quad,Plane.read,value,g,D,mixed_apply,map_add,
      LinearMap.add_apply,LinearMap.id_apply,h (U i) (E x),r]
    change _ = _ + (_ + R (T.mkQ (B (U i) (U i))))
    abel
  have l := congrArg R e
  simp only [Function.comp_apply,b] at l
  exact add_left_cancel l

inductive Chain (B : V →ₗ[F] V →ₗ[F] V) : Submodule F V → Prop where
  | start : Chain B ⊤
  | step {K T : Submodule F V} : Chain B K → T ≤ K → Plane.Stable T B →
      (Mass.Step B K T ∨ Law (finrank F K - finrank F T)) → Chain B T

omit [Fintype V] in
theorem Chain.stable (p : Chain B K) : Plane.Stable K B := by
  cases p with
  | start => exact fun _ _ _ => Submodule.mem_top
  | step _ _ a _ => exact a

theorem Chain.traced (p : Chain B K) (h : ∀ x y, B x y = B y x) :
    Traced B K (finrank F V - finrank F K) := by
  induction p with
  | start =>
    rw [finrank_top, tsub_self]
    exact ⟨0,Mass.start _⟩
  | @step K T p a _ b ih =>
    rcases b with b|b
    · exact Mass.advance ih a p.stable h b
    have e := Submodule.finrank_le K
    have c := Submodule.finrank_mono a
    have u := advance ih a p.stable h (show finrank F K =
      finrank F T + (finrank F K - finrank F T) by omega) b
    rw [show (finrank F V - finrank F K) + (finrank F K - finrank F T) =
      finrank F V - finrank F T by omega] at u
    exact u

theorem Chain.sharp (p : Chain B ⊥) (h : ∀ x y, B x y = B y x) :
    2 ^ finrank F V ≤ #(univ.image (value B)) := by
  have t := p.traced h
  rw [finrank_bot,tsub_zero] at t
  exact t.count

theorem obstruction (law : Law 3) (u : Earlier (finrank F V)) (h : ∀ x y, B x y = B y x)
    (bad : ¬Traced B ⊥ (finrank F V))
    (i : Plane.Stable K B) (l : 0 < finrank F K) :
    4 ≤ finrank F K ∧ ∃ x ∈ K, B x x ≠ 0 := by
  obtain ⟨q,v⟩ := Mass.obstruction u h bad i l
  refine ⟨?_,v⟩
  by_contra! h'
  have e : finrank F K = 3 := by omega
  have r := advance (smaller u h l) bot_le i h (by rw [finrank_bot,e]) law
  have d := Submodule.finrank_le K
  rw [show finrank F V - finrank F K + 3 = finrank F V by omega] at r
  exact bad r

open Cross.Ternary (Word eval)
variable {I Y : Type*} [AddCommGroup Y] [Module F Y] [DecidableEq Y]
    {E : V →ₗ[F] Word I} {R : Y →ₗ[F] V} {c : Word I} {d : Y}
    {L : Word I →ₗ[F] Y} {Q : Word I →ₗ[F] Word I →ₗ[F] Y}

theorem flat (G : Finset (Word I)) (g : ∀ x, c + E x ∈ G)
    (j : ∀ x, R (Cross.Ternary.jacobian L Q c (E x)) = x)
    (p : Chain (normalized Q E R) ⊥) :
    2 ^ finrank F V ≤ #(G.image (eval d L Q)) := by
  have t := projected (d := d) G g j
  rw [show points (⊤ : Submodule F V) = univ by ext; simp] at t
  exact (p.sharp (fun x y => by
    change -(R (Q (E x) (E y) + Q (E y) (E x))) =
      -(R (Q (E y) (E x) + Q (E x) (E y)))
    rw [add_comm])).trans t

end Mettapedia.Combinatorics.WitnessRigidity.Minor
