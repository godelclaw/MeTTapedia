import Mettapedia.Combinatorics.WitnessRigidity.InteriorSigns
import Mettapedia.Combinatorics.WitnessRigidity.DecoderThreshold
import Mettapedia.Combinatorics.WitnessRigidity.SignedSpectrum

/-!
# Cubic normal form for small ternary Boolean supports

Below twice minimum, at most three physical bits beyond the order
suffice. Reading and writing are affine. Testing code membership
by nonvanishing takes degree at most three.
-/

open Finset Module
namespace Mettapedia.Combinatorics.WitnessRigidity
namespace BoundaryRank

open Filtration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {f g h u v : Finset ι → F} {Y y x T : Finset ι} {i j : ι} {b c : Bool}
  {m n r s t a : ℕ} {U V : Submodule F (Finset ι → F)}


theorem three_extra (ind : Indicator f) (p : Pivot (twist f) Y)
    (low : weight f < 2*2^Y.card) : rank (twist f) Y ≤ 3 := by
  by_contra! no
  apply no_window ind Y.card
  refine ⟨p.lower,by rwa [weight_twist],?_⟩
  rw [dimension p]
  unfold rank at no
  omega

theorem projection_three (ind : Indicator f) (deg : DegreeLE f n)
    (size : Fintype.card ι = n+m) (pos : 0 < weight f) (low : weight f < 2*2^m) :
    ∃ S, m ≤ S.card ∧ S.card ≤ m+3 ∧ AffineProjection (twist f) S ∧
      DegreeLE (projected (twist f) S) (S.card-m) := by
  obtain ⟨Y,p,rfl⟩ := deg.pivot size pos low
  obtain ⟨S,sub,sz,q⟩ := minimum_coordinates p
  have r := three_extra ind p low
  unfold rank at r
  exact ⟨S,card_le_card sub,by omega,q,(p.lower.projected_cost _).degree⟩

theorem cubic (ind : Indicator f) (deg : DegreeLE f n) (size : Fintype.card ι = n+m)
    (pos : 0 < weight f) (low : weight f < 2*2^m) :
    ∃ (E : ι → Finset ι → F) (g : Finset ι → F), (∀ i, LinearForm (E i)) ∧
      DegreeLE g 3 ∧ ∀ x, f x ≠ 0 ↔ (∀ i, E i x = 0) ∧ g x ≠ 0 := by
  obtain ⟨S,_,s,a,t⟩ := projection_three ind deg size pos low
  obtain ⟨E,l,e⟩ := a.equations
  exact ⟨_,_,l,(t.cost.mono (by omega : S.card-m ≤ 3)).degree,
    fun x => (twist_ne f x).symm.trans (e x)⟩

open Observation

theorem validity (o : Vanishes (twist f) m) (q : AffineProjection (twist f) T) :
    ValidAt F (fun x : Points f => select T x.val) (T.card-m) := by
  have inj : Set.InjOn (select T) {x | twist f x ≠ 0} := by
    intro x hx y hy d
    refine q.injective hx hy (Finset.ext fun i => ?_)
    by_cases h : i ∈ T
    · have e := (select_mem T ⟨i,h⟩ x).symm.trans (by rw [d,select_mem])
      simpa [h] using e
    simp [h]
  refine ⟨twist (transfer (select T) (twist f)),degree_iff.mpr ?_,fun z => ?_⟩
  · rw [twist_twice,Fintype.card_coe]
    have a : AffineBits F (select T) := fun j => by
      simp only [bit,select_mem]
      exact LinearForm.bit F j.val
    exact (o.transfer_on (a.on_support _)).mono (by omega)
  rw [twist_ne,transfer_ne inj]
  exact ⟨fun ⟨x,h,e⟩ => ⟨⟨x,(twist_ne ..).mp h⟩,e⟩,
    fun ⟨x,e⟩ => ⟨x.val,(twist_ne ..).mpr x.property,e⟩⟩

theorem reversible (ind : Indicator f) (deg : DegreeLE f n) (size : Fintype.card ι = n+m)
    (pos : 0 < weight f) (low : weight f < 2*2^m) :
    ∃ S : Finset ι, m ≤ S.card ∧ S.card ≤ m+3 ∧
      let code := fun x : Points f => select S x.val
      EncodesAt (Observation.readings f) code 1 ∧ Decodes (Observation.readings f) code 1 ∧
      ValidAt F code (S.card-m) := by
  obtain ⟨S,d,s,a,_⟩ := projection_three ind deg size pos low
  have o : Vanishes (twist f) m := by simpa [size] using degree_iff.mp deg
  refine ⟨S,d,s,fun i => ?_,affine_projection a,validity o a⟩
  dsimp only
  simp only [bit,select_mem]
  exact read_bit F (fun x : Points f => x.val) i.val

theorem decoder_bound (ind : Indicator f) (deg : DegreeLE f n) (size : Fintype.card ι = n+m)
    (pos : 0 < weight f) (low : weight f < 2*2^m) :
    CanDecode (Observation.readings f) 1 (m+3) := by
  obtain ⟨_,_,s,_,a,_⟩ := reversible ind deg size pos low
  exact a.can.pad (by rwa [Fintype.card_coe])

end BoundaryRank
end Mettapedia.Combinatorics.WitnessRigidity
