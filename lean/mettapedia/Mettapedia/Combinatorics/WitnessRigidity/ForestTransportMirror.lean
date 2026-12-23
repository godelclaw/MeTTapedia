import Mettapedia.Combinatorics.WitnessRigidity.ForestTransportBound

/-!
# Represent a colored bipartite graph by two-element equivalence classes
-/

noncomputable section
namespace Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
open Finset JointTest TreeTransport UniformTransport
open scoped Classical


variable {I X : Type*}

def reading (σ : Palette I X) (i : I) (z : Bool × X) :=
  if z.1 then (σ i).symm z.2 else z.2

def across (e : Equiv.Perm X) (z : Bool × X) : Bool × X :=
  if z.1 then (false,e.symm z.2) else (true,e z.2)

def mirror (σ : Palette I X) : Palette I (Bool × X) := fun i =>
  have h : Function.Involutive (across (σ i)) := by
    rintro ⟨b,x⟩
    cases b <;> simp [across]
  ⟨_,_,h,h⟩

theorem two_points (σ : Palette I X) (i : I) (x y : Bool × X) :
    reading σ i x = reading σ i y ↔ x = y ∨ mirror σ i x = y := by
  rcases x with ⟨b,x⟩
  rcases y with ⟨c,y⟩
  cases b <;> cases c <;> simp [reading,mirror,across,Equiv.eq_symm_apply]

def collapse (σ : Palette I X) (e : I × Bool × X) : I × X :=
  (e.1,reading σ e.1 e.2)

theorem endpoints (σ : Palette I X) (e : I × Bool × X) (w : Bool × X) :
    Incident left (right σ) w (collapse σ e) ↔ w = e.2 ∨ w = mirror σ e.1 e.2 := by
  rcases e with ⟨i,b,x⟩
  cases b <;> simp [Incident,left,right,collapse,reading,mirror,across,or_comm]

theorem mirror_forest {σ : Palette I X} {m : ℕ} (h : LocalForest left (right σ) m) :
    LocalForest left (right (mirror σ)) m := by
  intro s hs r
  obtain ⟨f,hf,hr,hi⟩ := h (s.image (collapse σ)) (card_image_le.trans hs) r.2
  let g (e : I × Bool × X) :=
    if f (collapse σ e) = e.2 then left e else right (mirror σ) e
  have hg (e) : Incident left (right (mirror σ)) (g e) e := by
    unfold Incident g
    split <;> simp
  have proj (e) (he : e ∈ s) : (g e).2 = f (collapse σ e) := by
    have hu := (endpoints σ e _).mp (hf _ (mem_image_of_mem _ he))
    unfold g
    split
    · exact Eq.symm (by assumption)
    exact (hu.resolve_left (by assumption)).symm
  refine ⟨g,fun e _ => hg e,fun e he heq =>
    hr _ (mem_image_of_mem _ he) ((proj e he).symm.trans (congrArg Prod.snd heq)),?_⟩
  intro x hx y hy he
  have heq : collapse σ x = collapse σ y := hi (mem_image_of_mem _ hx)
    (mem_image_of_mem _ hy) ((proj x hx).symm.trans ((congrArg Prod.snd he).trans (proj y hy)))
  have hc : x.1 = y.1 := congrArg (fun z : I × X => z.1) heq
  apply Prod.ext hc
  rcases hg x with h₁|h₁ <;> rcases hg y with h₂|h₂ <;>
    rw [h₁,h₂] at he <;> simp [left,right,hc] at he
  · exact he
  exact he

end Mettapedia.Combinatorics.WitnessRigidity.ForestTransport
