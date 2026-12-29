import MettapediaFourColor.LocalPortBinaryPalette

/-!
# Counting distinct copies without counting translations
-/
namespace FourColor.Augment.Local.Port.Vertex.Binary
open SimpleGraph Relation Mettapedia.GraphTheory.FourColor
open Port.Dual Dual.Moment RimWord
open Crown (ink)
open Wheel.Parallel.Ternary.ThreeFives.Diameter
open Chamber.Layer Cube
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10

variable {W : Type} {H : SimpleGraph W} {p q : W → Ink} {r : W → Ink}
  {X Y Z : W → F2} {a b c : Ink} {n : ℕ}

variable [Fintype W] {z : Fin 6 → W} {ι : Type} [Fintype ι]
attribute [local instance] Classical.propDecidable

theorem copies (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (Q : ι → W → Ink) (path : ∀ i, Vertex.Route H p (Q i))
    (rim : ∀ i, Q i ∘ z = pair west hinge) (inj : Function.Injective (record H ∘ Q)) :
    ((Fintype.card ι * 6 * (levels H).card : ℕ) : ℤ) ≤ Chamber.frequency (reach H p) z 6 := by
  let src := ((Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset (Fin 6))) ×ˢ levels H
  let f (a : (ι × Fin 6) × (W → Ink)) := (palette a.1.2 ∘ Q a.1.1) + a.2
  have bound : src.card ≤ ((reach H p).filter
      (fun r => Six.signature (r ∘ z) = Chamber.signatures 6)).card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨⟨j,i⟩,v⟩ hv
      have h : Flat H v := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
      have a := (path j).trans (palette_route (Vertex.route_proper ok (path j)) i)
      exact Finset.mem_filter.mpr
        ⟨member.mpr (a.trans (h.route (Vertex.route_proper ok a))),named d (rim j) h i⟩
    rintro ⟨⟨j,i⟩,v⟩ hv ⟨⟨l,k⟩,u⟩ hu e
    have h : Flat H v := (Finset.mem_filter.mp (Finset.mem_product.mp hv).2).2
    have g : Flat H u := (Finset.mem_filter.mp (Finset.mem_product.mp hu).2).2
    change (palette i ∘ Q j) + v = (palette k ∘ Q l) + u at e
    have eq := congrArg (record H) e
    rw [h.stable,g.stable] at eq
    obtain ⟨rfl,vw⟩ := indexed d (rim j) (rim l) eq
    obtain rfl := inj (show (record H ∘ Q) j = (record H ∘ Q) l from vw)
    obtain rfl := add_left_cancel e
    rfl
  have count : src.card = Fintype.card ι * 6 * (levels H).card := by simp [src]
  rw [count] at bound
  unfold Chamber.frequency Chamber.entry
  rw [Finset.sum_boole]
  exact_mod_cast bound

/-- Each distinct edge assignment at the chosen named rim accounts for at
least 108 distinct physical edge assignments in a trapped class. -/
theorem Trapped.lower (d : PlanarCuts H z) (ok : Vertex.Proper H p)
    (t : Trapped H z p) (Q : ι → W → Ink) (path : ∀ i, Vertex.Route H p (Q i))
    (rim : ∀ i, Q i ∘ z = pair west hinge) (inj : Function.Injective (record H ∘ Q)) :
    Fintype.card ι * 108 ≤ (sheets H p).card := by
  have cl : Closed H (reach H p) := ⟨fun _ h => Vertex.route_proper ok (member.mp h),
    fun _ h _ a => member.mpr ((member.mp h).tail a)⟩
  have prop (q) (h : q ∈ reach H p) : RimWord.Proper (q ∘ z) :=
    fun i => cl.good q h (d.rim i)
  obtain ⟨u,n,eq⟩ := Chamber.rigid d.divides cl prop (fun q h => t q (member.mp h))
  have b := copies d ok Q path rim inj
  rw [eq] at b
  change _ ≤ u + 0 at b
  have w : (Fintype.card ι * 108) * (levels H).card ≤ (reach H p).card := by
    rw [show (Fintype.card ι * 108) * (levels H).card =
        (Fintype.card ι * 6 * (levels H).card) * 18 by
      rw [show 108 = (6 : ℕ)*18 by decide]; ac_rfl]
    omega
  rw [accounting ok] at w
  exact Nat.le_of_mul_le_mul_right w (levels_pos H)

theorem Trapped.many (int : Contour.Integrates H) (s : Triangles H)
    (d : PlanarCuts H z) (ok : Vertex.Proper H p) (t : Trapped H z p) :
    216 ≤ (sheets H p).card := by
  obtain ⟨q,r,g,f,u,v,w⟩ := t.twice int s d ok
  let Q : Bool → W → Ink := fun a => if a then q else r
  have paths : ∀ i, Vertex.Route H p (Q i) := by rintro (_|_) <;> first | exact f | exact g
  have rims : ∀ i, Q i ∘ z = pair west hinge := by rintro (_|_) <;> first | exact v | exact u
  have inj : Function.Injective (record H ∘ Q) := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (w.ne h.symm).elim
    · exact (w.ne h).elim
    · rfl
  simpa using t.lower d ok Q paths rims inj

end
end FourColor.Augment.Local.Port.Vertex.Binary
